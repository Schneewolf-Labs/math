import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part164
noncomputable def c0M : Machine 4 := unpackMachine4 714372877
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0ce0f3800233f4ffd0038c3d03c43f1033003030c03f00f300fd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1034372877
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803333f400200380f10fc40cc00c00f00f30c3d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 459972877
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce300c03230f4cfd00380f10fc40cc00c00f00f3003d
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 715972877
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30cccfd00c800e0f300f100c3c300330c3d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1099972877
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303383ce00c8cfd3ff400e30f40f10fc40cc00c03f00f300fd
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 3276932877
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc403d30c7c3103c40cc0f300f000c0c300fc0031
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3ce00cc00f3ff400e03f4cfd0ff40ce
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 4556932877
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00cf0003800fd0cff403ce03fc40fcc003c403f0000c0303000330303d
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 5836932877
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f130f40cc00c0c300fc03cc
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce3ff400e0338033
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 9676932877
noncomputable def c8tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f300ccc330ccccfc0ff000c0c300fc3ff0
noncomputable def c8tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4331ccc40f1c0c4c313f33fcc00c7c31
noncomputable def c8tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c8tll c8tlr
noncomputable def c8trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dcfc4ff1ffc40fd
noncomputable def c8trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f3ce00cc00f033b0cefff400ec0383ce
noncomputable def c8tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c8trl c8trr
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tll_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tll.values = true := by
  decide +kernel
theorem c8tlr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tlr.values = true := by
  decide +kernel
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c8tll c8tlr (by decide +kernel) c8tll_closed c8tlr_closed
theorem c8trl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trl.values = true := by
  decide +kernel
theorem c8trr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trr.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c8trl c8trr (by decide +kernel) c8trl_closed c8trr_closed
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 12236932877
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f43cc03c43f10fc0ff000c0c3033c00cc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c333003c0cf03383ce0ff4ffd0038033
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 16076932877
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c43f103303cc00c0c300fc0c31
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce33f4ffd00383ce
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 17356932877
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5729734001c01deb01d09e6b9aa874277ae6aa26a9e6b9aa800003ba5cd26a98077aa8742601deaa1d038000180000000006026a3800018000000025c526a9deb9aa8
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15355735ccd84d55cd73361350ef5ccd00015cd5ae55350ef5ccd03a03bd73361350003b9d03a0000ee74002800048d001d9ae6b00000000328154d4000ee740000ef56b9
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1978374848) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a9deb955674277ae555a6a98077556001d7ae609800766b9826742601dd559d09800050e001c0002098006e6b94d5001a01dd354006deb94d59aa600014380070077826
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x213557359e703a15cd679c0e80ef59e754d43bd679e1350ef59e754d55cd679d53500039df84d4000e77e135000038374279ae5559535000038303a00000e0c0e800039df
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656947639638) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62368472269) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae6f5c8077ae6a3bd40018000), (unpackWindows 7 3 5 0xe84e6a981d0001d09a95350000), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1978374848) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656947639638) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62368472269) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 18636932877
noncomputable def c12tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf33ff003330cc0fc33f000c0c30f0c0ff0
noncomputable def c12tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f7ff130f40fd0fc73f1ff300f1c3c4ff1
noncomputable def c12tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c12tll c12tlr
noncomputable def c12trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce00cc0cec3383ce3ff7ffdf3f43fdcff400e
noncomputable def c12trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c12tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c12trl c12trr
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tll_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tll.values = true := by
  decide +kernel
theorem c12tlr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tlr.values = true := by
  decide +kernel
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c12tll c12tlr (by decide +kernel) c12tll_closed c12tlr_closed
theorem c12trl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12trl.values = true := by
  decide +kernel
theorem c12trr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12trr.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c12trl c12trr (by decide +kernel) c12trl_closed c12trr_closed
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 21196932877
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f300f10fc43f000c0c3003c00cc
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce33f4ffd00383ce
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 22476932877
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f130f40cc00c0c300fc03cc
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce3ff400e0338033
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 25036932877
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cc0033300cc0c33303f0000c0303000fc0c3f0
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1c03c40ff1c3fc73fccc3f30cfcc0ff3000f1
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00eccff4f3fd0003b00fdcffc4303d003f433fd
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ffc0fccc3f3003ff0033c0f38c3ce000cc03f3
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 2316932877
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f33f400e03380f10fc40cc00c00f00f30c3d
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1165892877
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f300cc00e0c383330308c3d3cf40cc00c033003c43c2
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 1166052877
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f313333ccc00c00ccc330331
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c30800ec03bc3d33c7cf130f40c2
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 730372877
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf300ccc330ccccfc0ff000c0c300fc0c0c
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc4c3d
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38302cc08f02000b002cff4ffdfff4c02
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3cf38033033b0ce0f3b033
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 731972877
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d33f40f13f33fccc3c70cc0f33c0c00c3c3003333cc
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3033b0ce30ccf32fcc833200cb032ccc800e
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1182052877
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d33c4c3df0f433100c00cc33300f1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333033803330cc30e030800ec03b30e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1182692877
noncomputable def c22tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0cc3c33cf00cfc33330000c33030cf0c33f30
noncomputable def c22tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc333c0c0cc33300c0ffc33ff00c0303c0c
noncomputable def c22tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c22tlll c22tllr
noncomputable def c22tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcccff333ccccfc3000cccc33333cc
noncomputable def c22tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff433fd03ff4ccfd0c0f43c3d303f4c3fd
noncomputable def c22tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c22tlrl c22tlrr
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c22tll c22tlr
noncomputable def c22trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8cf32300c8cc3230cc800f2
noncomputable def c22trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338c30e33c380c0e33fc8000e30038cc0e
noncomputable def c22trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c22trll c22trlr
noncomputable def c22trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cccfce000ccc3ce03338ccce00f380fce
noncomputable def c22trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc33330f0cf3c3300ccf3333
noncomputable def c22trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c22trrl c22trrr
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c22t⟩
theorem c22tlll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlll.values = true := by
  decide +kernel
theorem c22tllr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tllr.values = true := by
  decide +kernel
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c22tlll c22tllr (by decide +kernel) c22tlll_closed c22tllr_closed
theorem c22tlrl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlrl.values = true := by
  decide +kernel
theorem c22tlrr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlrr.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c22tlrl c22tlrr (by decide +kernel) c22tlrl_closed c22tlrr_closed
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trll.values = true := by
  decide +kernel
theorem c22trlr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trlr.values = true := by
  decide +kernel
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c22trll c22trlr (by decide +kernel) c22trll_closed c22trlr_closed
theorem c22trrl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trrl.values = true := by
  decide +kernel
theorem c22trrr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trrr.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c22trrl c22trrr (by decide +kernel) c22trrl_closed c22trrr_closed
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 35332877
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8b9201cd6e00c880735b8000001cd6c00004d735b04b9201cd6e000000076140000399d8522e48000180000000006012e48000180032200006000002e67614
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22e4ae6b74c0322b9add322e48e6b74c032239add312e4ae6b74c8b92000dd300c8800374c8b9335cd6e00c8cd735b84b92000dd312e48e6b74c
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298369295800) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280733ad000b35cceb59170e6b9a5725cb9ae6959172e6b9a5725c000e69591700039a5000039aca040002e6b281000a0000e35c970e6b9a5
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c974d734ae645d35cd2b80064d7389e725c01cd2b991700734ae645c0001238006000089e001839ae7140062e6b9c5725c0001238006007389e
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1610627525) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980735cd639ac0018000), (unpackWindows 7 3 5 0x645917392e001917252e48000), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298369295800) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1610627525) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 426372877
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff003330cc0fc33f000c0c30f0c0ff0
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ff1ffc4c3dc3c43f13f33fcc03c73f1
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c02f00803ecff4ffd33f7cfd0ff7ffd
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 746372877
noncomputable def c25tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf300ccc3303cccfc0ff000c0c300fc3ff0
noncomputable def c25tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc7ff130f43f1ff300f1c3c73f1
noncomputable def c25tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c25tll c25tlr
noncomputable def c25trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c02f00803ecff4ffd33f7cfd0ff7ffd
noncomputable def c25trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c25tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c25trl c25trr
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tll_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tll.values = true := by
  decide +kernel
theorem c25tlr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tlr.values = true := by
  decide +kernel
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c25tll c25tlr (by decide +kernel) c25tll_closed c25tlr_closed
theorem c25trl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25trl.values = true := by
  decide +kernel
theorem c25trr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25trr.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c25trl c25trr (by decide +kernel) c25trl_closed c25trr_closed
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 1066372877
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff003330cc0fc33f000c0cf0f3c0ff0
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcfc4ff1ffc70f13f33fcc03c43f1
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e300bc0200f8ffdf3f43fdcff7ffd
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 491972877
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c803e03c40300330c3d
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 747972877
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4fccff300f1c3303cc00c3c3003333cc
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f80fec3fbc3233f7cfd30c803e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1131972877
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c00ccc3333cc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f80fec3fbc3233f7cfd30c803e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 7724772877
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00f8cf23fc833e30c8c3d3cf40cc00c033003c4f32
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 431972877
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c3d3cf40320c300cc00c033000300f1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0cc030fc803e0cf8f03
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 14572932877
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f00f8c3d33f40fe0fc43cc03c40f000c3c30033003d
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 2028932877
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133303cccf300cc00c3030f0c30cc
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0f80fe30cccfd33c4c3df0f403e
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 3308932877
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4fccff33031c3303cc00c3c3003333cc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c3333f7cfd03c70f130f403e
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 5868932877
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf300ccc3303cc0fc33f000c0c30f0c0ff0
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc4c3d
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3fecff803300f80fecff4ffdfff70fe
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 9708932877
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f00f8c3d33f40fe0fc43cc03c40f000c3c30033003d
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 10988932877
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303ccfd00f80fe0f300f100c3c300330c3d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 12268932877
noncomputable def c38tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f3303c3c0fcf00f0c0fc30000c030303c0c03330
noncomputable def c38tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd0f0f400fd0c3f40ff100f300fcc003c4303d
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c38tll c38tlr
noncomputable def c38trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3300ff800330c0cc00fe0cff4003e030f80cfe
noncomputable def c38trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf00c3c330f0c33c0c0f0cccc000f0c03c3c0f
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c38t⟩
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tll.values = true := by
  decide +kernel
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlr.values = true := by
  decide +kernel
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trl.values = true := by
  decide +kernel
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trr.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 14828932877
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fccfd00f80fe0f300f100c3c300330c3d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 16108932877
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31cf30fccff330cc00c3c3003303cc
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cfcfdc3c4c3d33f403e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 18668932877
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cf30fccff330cc00c3c3003303cc
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c33f0cc03e30f4cfdf3f40fe
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 21228932877
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fccfd00f80fe0f300f100c3c300330c3d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 22508932877
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f130f40cc00c3c300fc03cc
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30ccc3f33fc0fe0ff4ffd00f83fe
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 23788932877
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fccfd00f80fe0f300f100c3c300330c3d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 25068932877
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f130f7fcccf30fcc03c4cccf3300cc00c3c30c3303cc
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffff3cfccff330ff0fe30cf03ef3f403e03f83f3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 878052877
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e03c40300330c3d
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 4972932877
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c975cd73200e8d735cc88c9603d73200e880f5cc85c975cd732000000f56b800015cd5ae00001ea971400000000600000000971400019aa5c5172580f5cc8
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x70007ac5001c7ae6b15d1966b9aad000a03d52d4002d7354b592e47ae6ab5d191eb9aad00007ab4a0400066ad281000a00012364b966b9aad
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24b957355e674655cd579800757358a692e403d5799d1900f55e674640002e7800700008a692e4001eb75d190007add92e40002e7800700f58a6
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2325e6b995703a39ae655e3259eb995703a27ae655d725e6b99578c96001e55c0e880079575cae0000e0e32b80003835c96001e55d7259eb9957
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62411244419) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986763461) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x335c9eb9ae6a03d40038000), (unpackWindows 7 3 5 0xe8ca4b901d1001d192d7258000), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62411244419) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986763461) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 15276932877
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fccfd00f80fe0f300f100c3c300330c3d
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 8940932877
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f8c3d3cf40cc00c033003c433e
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14138372877
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab79de6a2aaade779a802aa01de6a2aaa80779a8000179de6a00000ee761400013b9d852aaa8000180000000006000aa80001800000001d85000000779a8
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb79dcf340050003bd500013bcca04002800038d000a01dcf36aaacef375c0000000ca06aaa8ef375caaaa000dd700aa8ef375c02ab3bcdd700000ef3281
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45768259420) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13bc54c80aa800953a001979de278000001153200003bc54c9557000048e001800022780054ef3bd500143bcef555550ef3bd555553bcef54006007789e
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1401deb1c0055e77ac7555401dea9d5555e77aa700140002b1d55700774ce555d79dd3380aacee953a02aa3ba54eaaaa8ee953aaaab3ba54e95550000aa7
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931986306362) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926040533) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3b80779de63bcc0018000), (unpackWindows 5 3 5 0x555502aaaaa80050000), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45768259420) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931986306362) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926040533) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 187172877
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303030803e03c40300330c3d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 14396932877
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a77adeaa26a9deb7aa802a601deaa26a98077aa800017adeaa00000ee761400015b9d8526a98000180000000006000a980001800000001d8500000077aa8
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d4000ef340050ef5bcd00015bd4a04002800038d0014000ef366a9d6f575c0000000ca066a98ef575c9aa6000dd700a98ef575c02a75bd5d700000ef5281
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45499823964) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d4000269d53500779a700197ade27953700774d654dd7add359537000048e0018000227800280773d500155bd6f3553556f5bcd000b7adcf54006007789e
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1401de71c0055eb79c702a75ba54ee6a9d6e953b0014000271e6a9800953b02a63ba54ec00056f1533000000454cc0000ef153302a600254ee6a98ee953b
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457435408807) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457351777229) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b8077adea3bd40018000), (unpackWindows 5 3 5 0x4d5302a6a9a80050000), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45499823964) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457435408807) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457351777229) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 573252877
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e03c40300330c3d
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 574852877
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330f33e030f03e0cc803e0cf8f3d30f7c3d03c40300330ccc33c7f3d
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 765572877
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc3330c0cf0300cccfc0ff000c0c300fc3ff0
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f43f1cfc4ff1ff300f10f333cc3f330f1
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e03fbffdc00803e0ff73fdc3f4cfdf3f4ffd
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f30ffb3fe00cccf3
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 766212877
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0200f80f100c0c0c0330c3d
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 767172877
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d03c70f13f303cccf33fcc33300ccc330c0c00c3c30f033ccc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cf0f333cc3f330cc0fec3f803ef3f7032c0f80f3
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1214052877
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3df3f4cf13fc4c3d3f3033100c00cc33300f1
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f333cc3f3c3f83fe0f0803ec0fb3fe
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1214692877
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf3fec3f83fe03cc03e30f43f23f300300330ccc03c703e
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 452977
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xc3d0c0803003300f1
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 77412977
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c20038c3d00c00cc03c4302
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 141412977
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000cc3d0c080c230c7c3100c00cc00c40f1
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 205412977
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c20038c3d00c00cc03c4002
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 269412977
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c20038c3d00c00cc03c4302
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 397412977
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c20038c3d00c00cc03c4302
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 461412977
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000cc3d0c080c230c7c3100c00cc00c40f1
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 525412977
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c20038c3d00c00cc03c4002
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 589412977
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c20038c3d00c00cc03c4302
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 781412977
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030800ef0c40f100c00cc30c4c3d
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 845412977
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0c20038f020c0b302030b00230f400203c403003330ccc3c4c02
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 909412977
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc00e00ccc3330f430200c00cc03c40c2
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1101412977
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0c20038c3d00c00cc03c4302
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1165412977
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0c20038c3d00c00cc03c4302
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1229412977
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc000e000cc00f30c0f40302000c000cc003c400c2
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 157412977
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000cc3d0c080c230c7c3100c00cc00c40f1
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 285412977
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c20038c3d00c00cc03c4302
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 477412977
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000cc3d0c080c230c7c3100c00cc00c40f1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 797412977
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030800ef0c40f100c00cc30c4c3d
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 925412977
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc00e00ccc3330f430200c00cc03c40c2
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 109412977
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4002c3c4cf130f70cc333300c00c303003300f1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c03e0cfb33e3c080c23008302cc0b0c2
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 173412977
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c00ccc330c31
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0c200fbf020c0b3023c080c2
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 237412977
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c30803e3c08302cc080c2000b0f130f70cc00c00cc03c7002
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 301412977
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f003c308f02030803e0c0b0f130f70cc00c00cc03c7302
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 429412977
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c302030803e03c4c3d00c000c0330002
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 557412977
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0c200f8c3d00c00cc03c4302
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 813412977
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80f100c00ccf0c4c3d
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 877412977
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c3d00080f100c00ccc3330f1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 941412977
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33030803e30ccc3d00c00cc03c4302
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1069412977
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f8c3d00c00cc03c4302
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 509412977
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc300f833e0c08f3dfcf40c230f40f133c4ccc00c00cc0cc7c3d
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 128772977
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c302030c3fd03f4cfd3ff403d03c43f1033003003c03f00f30c3d
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 195972977
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0800e03c40300330c3d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 199172977
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3d0c0800e30c7c3100c00cc00c40f1
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 202372977
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e000cc3d00c00cc03c4002
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 205572977
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e000cc3d00c00cc03c4002
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 211972977
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0800e03c40300330c3d
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 215172977
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3d0c0800e30c7c3100c00cc00c40f1
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 218372977
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e000cc3d00c00cc03c4002
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 221572977
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e000cc3d00c00cc03c4002
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 227972977
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133303cc3f30ff03030cf000c0c300fc00cc
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c33e03f83fe3ff430203f4cfd0ff403e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 231172977
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f430200fbc3100c00cc30c40f1
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 234372977
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030c03ecc08f02000cc0230f400203c403003330ccc3c4302
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 237572977
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30cc03030c03ecc08f02000f00230f400203c403003330ccc3c4302
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 243972977
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fe030c03e3ff430203f8c3d03c43f1033003003c03f00f30cfd
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 247172977
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e03c40300330c3d
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 253572977
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e03c40300330c3d
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 2816772977
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3d0c080c330c7c3100c00cc00c40f1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 4096772977
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c08003030cc3d00c00cc03c4002
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 9216772977
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3d0c080c330c7c3100c00cc00c40f1
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 15616772977
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f4302030fc3100c00cc30c40f1
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 16896772977
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3000f3023c0b003300b0f130f70cc00c00cc03c4302
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 509572977
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030ff3df0f4f3d0c080f133c4ccc00c00cc0cc4c3d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 768772977
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc080f303c40300330c3d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 835972977
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f43f1cfc70f1cf300f133c4ccc03330cc0fc0030c0c00f0c0303cc
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf0333338fce03cc30e3c08c0e0c08cfd3ff4c02cc0b30e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 839172977
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc0e03ccf020c0b302fc0b0f1f0c40f1c0c403003330cc30c4c3d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 842372977
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc0ecc08f0200ccc0230f700203c403003330ccc3c4302
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 845572977
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3303b3023c0b033300b0f130f70cc00c00cc03c4302
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 851972977
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203c70f130f40cc00c000cc0330cc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 855172977
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc403d30f43cc00c00f003300f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce03ccc0e33f4ffd0c08f0e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 858372977
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0230f4002c0080f100c00ccc3330f1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf00ecc08f020038c0e
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 867972977
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc0f33fccffc3c0c00c3c30f3c00cc
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03ccc3e33f4ffd0c08f3e
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 871172977
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80f100c00ccf0c4c3d
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 874372977
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc0230f4c0203c403003330ccc3c4302
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 877572977
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008c3d30080f100c00ccc3330f1
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccc3ecc08f02fc0b033
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 883972977
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e03c40300330c3d
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 887172977
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f130f43cc00c03f003300f1
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03ccc3e0ff4ffd0c08cfe
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 3456772977
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3ccf020c0b302fc0b0f1f0c40f1c0c403003330cc30c4c3d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 4736772977
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c3dc0080f100c00ccc3330f1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3ccc333c0bf0200cfc33
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 8576772977
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f00ccc33f0ccc3d00080cc00c000c03c4302
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 9856772977
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc403d30f43cc00c00f003300f1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f333f4ffd0c083f3
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 16256772977
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30203cc0f100c00ccf0c4c3d
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 17536772977
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c3df0080f100c00ccc3330f1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 21376772977
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f303c40300330c3d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 22656772977
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f130f43cc00c03f003300f1
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f30ff4ffd0c083f3
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 3712772977
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c43f100f40cc00c00f00fc03cc
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c30233f43fd3ff43c2
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 16512772977
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00cc03c4302
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 206052977
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c700310c0c4f0313c333f0cc000c000ccc03300031
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333313f0c7fc310ccc43c31c30c4cc31f30c73c31
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c0bf03d0000803023c3c7f0f1fccc400f1c03c4303d
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c3fcc3800033030f330ef0c0b000e0cc38f30e
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1310052977
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13f3300c310ccc4f0cc000c00330003300ccc
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ffccf403020cc3bf03d033c4fcf10c0f4333d
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 3870052977
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380c0f0c0f7f03d00c083331003c4f0cc000c000cc030c4f0f1
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 7710052977
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc380c0fff0f7f03d0f0f403023c3c43331003c4f0cc000c000cc030c4303d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 8990052977
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812ef200558b005bc9f562c2ef327d58b000049e961400000000600000424f1800000002585005b801562c
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2dd60002a94002812cb99000af4b2e64002c24f48d00009618a040003212281000a00012340003212795
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77476481) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xde560002b5405dbeaccc1000b5643724bbcc9f55b1016e00256c405bc9e95b12ef200556c405d82accc1
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb56425bc05dbeac8660001564245c002beac85e000004b0c080003d2c302000a0ab217805d82ac866
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3819771853525) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787524942501) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x93ea00559095590849efab01563d2c025927a40048000), (unpackWindows 5 3 5 0xbb2ef202dc0028000), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77476481) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3819771853525) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787524942501) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 10270052977
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac742a64002c1d0a990000e818a04002800048d000a04b2a66f9b801362c0000000ca0405a801362c000000006000000009614ae6e004d8b00002586281
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5acd8ecc1ae6f363b30737cb1d0bb92d730742ee737cc1d0bb92d7209b2ee737c826cbb9016a00256c6b9b80135b1be6e004d6c4b5cb1d0bb9
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778865478053) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d7209b1d7b37c826c75e000a09b1d58002b1d0756000b0741d58000012c3020000c740c0af9bba0ecc1016ae83b306b9bba0ecc1cdd6000273400041d0302
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b9bba0e867be6ee83a19eb9bcd8e867be6f363a19c05aba0e8670001363a05c0003a0e817cdf2c741d78b5cc1d075ecdf30741d7805acd8e867
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780796757854) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638445249) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1383a0c741d074d8e04d804b00048000), (unpackWindows 7 3 5 0x19be4b5cdf37ae6e02d40028000), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778865478053) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780796757854) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638445249) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 14110052977
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf30f0cc3f33003f0000c033300fcc000cc
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc4f0f13f3c43f313ff300c310ccc400f1
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3f7f0fd033f7f33d3ffc4303dfc0f7ff3d
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc330e0fc380302fcff43ffdffff40f02
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 15390052977
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380c3f0c0f7f03d00c083331003c4f0cc000c000cc030c4f0f1
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 16670052977
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f13cfc400f10ccc43f313c3c403cc3cf3000cc000c000f03c3300c31
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e030fc3f020cc080f020cc3830fdfc3f43c3dfc0f40c3dff0f40302
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 20510052977
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c403f10ccc43f31003c403cc3cf3000cc000c000f03c3300c31
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e030fc030203c08330eff0f430fd0c0f7f03d0f0f7f0fd
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 21790052977
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc380c3fff0f7f03d0f0f403023c3c43331003c4f0cc000c000cc030c4303d
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 238052977
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0f1fc0c40c310ccc43031cc0c4f0cc000c000ccfc330f031
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c3fc30cf33efccfb3003f00f8333efc0f4c00200c0b333e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 878052977
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f13cc7f31f3c403130c4ccc00c00ccf333c31
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc333cfbf3efccfcc2f0f8302fcf7c02fc0833e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1342052977
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1640ab3110b75e9f562c016fa7d58b000902acc440001a7a5850b75801562c00000000600000634f1800000002585005b801562c
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf4b2e64002e34f48d0000cc69e54002812cb9900009618a04000331a2810164fab311000000032810001a78ca04002800048d
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2481638468) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5662fa6eb5e34fad5016e0ab178405bbeac5e12dd600556c4b75e9f55b12dd78d3ea9405b80095b1016fa7a56c6eb58000ad5
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d59195f000a0ab2378002beac8de0001564645c0005598d4a0000f4b0c0805b82ac8ae016efab22b8002d598d4a
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1229570) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787455412901) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x663556634fa8015c69efab01563d2c0259a7a40048000), (unpackWindows 4 3 5 0x16e5bac0028000), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2481638468) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1229570) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787455412901) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part164
