import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part171
noncomputable def c727M : Machine 4 := unpackMachine4 12691845477
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3c08cc23f080f100c033000f0c02
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cf00fcc3f333033b03330ccf33
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 25491845477
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38cc23f08c0e03c4c0200c033000f0f02
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 5075845477
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38f0230380f100c033000f0c02
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f30f3b033cccccf3
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 8915845477
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33038c023c0803c00c033003c4f0e
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 11475845477
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f03303cccf3300830200c003c03c4c0e
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 15315845477
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300bcfc03c7c3c00c003c30f0cfc
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf3303bc0ec0cfcf3
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 24275845477
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03333cc0ff30083c200c003c03c4c0e
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 11028645477
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f0038c0e00cc0023008c3100c003c03c7c02
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 23828645477
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0233c4c02f008c3c00c033000f00f1
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033833300fcf0e0308c0ef03bf0e
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 23956645477
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308f0203080f100c003c0cf0c02
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cfccf33c38cce0ccc03f
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 1301037477
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff13cf3f3c03c403cf0f00f000c3c30c3c033c
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f333bcce0c3ccf2f3c8c323337ccdf0c8c0e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 2581037477
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3230380f100c3c3000f0ccd
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 3861037477
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f1333703c00c3c3000f0c3c
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0ef0c80f2c3c830f
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 7701037477
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3830f3cc8fcd30c8c0e03c7ff000f3f3000c3c30f3c0ccd
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 8981037477
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3038f0e30c8ccd3f34f3200c7ff000f3f3000c3c30f3c00f1
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 15381037477
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c3c00c3c3000f3c3c
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc0ef334c32f0cbc0e
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 16661037477
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3cbc3233c8c0ef3340f1333403c00c3c30f0f0c32
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 20501037477
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf003c30f3c3c03c3cf000c3c30fcc3ff0
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c43f13337cfcfcf00fc33f3ffc
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bcf23fcbff23ccbf32ff34c32f0c8cf2
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff3833f3cffcce3c3bf0e3338fce
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 21781037477
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3833f3cc8fcd30c8c0e03c7ff000f3f3000c3c30f3c0ccd
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 23061037477
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37ffc3cf3f3cf3f00f1
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ef3c8ff2ffc80f2f0c8f32fcc8cf2
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff3833f3cfccce3c3bf0e033bcce
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 1301117477
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3230380fc00c3c3000f00f1
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 3861117477
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff000f3f3000c3c300cc3cf0
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0ce0f38c0e3ff4c323cc8f0e
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 7701117477
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3038f0e30c8cfd3ff4f3200f3cf0ffc033000c3c30fcc00f1
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 8981117477
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6e39aa33005b80038ccbc6e000e33005b8e6a8cc00000019a5005b80064c400000000602e9a8000180036a0000602f1b80064c4
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8de239aa77400680039d5000a39aa774b788e6a9dd0000a9b8a04b7480039d5bc6ea9aa3300000003281000039a8a0637480039d5
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24606320844) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2de201ceeaa3748000a9a001a0002a680028073baa2de20000c3a378800030e2de2a9aa776378aa6a9dd000a0000c38b748000a9a
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1bcd53547bc6e01cd49c0000073537016f354d51c0004d537172de3354eeaa378cd53baa000b354eee805b8073527
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437528632234) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 715565533) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26a9807354d439a80018000), (unpackWindows 9 3 5 0x5e37016f1bc4b78800d8dd25ba40028000), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24606320844) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437528632234) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 715565533) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 14101117477
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f0c3c00c3c3000f3c3c
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc0ef3f4c32f0cbc0e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 15381117477
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3230380f100c3c3000f0cfd
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 16661117477
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7f3c03c4cfdf0f033c00c3c3000f0f3c
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3383ff3ffcc0ef0c8cf2f3c8cce
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 20501117477
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40f10fc4ffcf3f03fcfff0f3cf0f033c00f0030f0c03f030f3f3c
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3f38ccef33bfce3038ff2ffc8cf230cbc32f3cbc0e
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 21781117477
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd9ae344bc9a66000df100d98e344bc036600192f26998e344bc9a66b8d12f00000e346940000b8d1a500d9800018000000000602699800018000000019a5269980064bc
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b348e2b8cd001a38ae33400680038cd4cd2000e335b3480038cd4cd238ae3340000003281000038aca06699ae2b7c49a6638adf100d98e2b7c40366b8adf100002e2b281
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58384725956) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c571a2e4cdf15c68b93378071a2e001a00026680028071a2e6cde01c68b9b37800030e4cd20002668002800030e6cd2b8ae334006ae2b8cd4cde0000c39b34800099a
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c56dc00045715b7036601c569e699c5715a7036715c569db34c5719d2001b15c674800680719d24cd201c6749b3480719d24cd315c674a69980715a7
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870396856878) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319811332301) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b880715c5638ac0018000), (unpackWindows 6 3 5 0xd9cd33001ad9a53348000), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58384725956) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870396856878) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319811332301) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23061117477
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf003c30f3c3cfcc3cf000c3c300cc3ff0
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4cfdf3f4ffcfcf0cfcf3f3ffc
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383f23fcbff2fcc8cf230cbc323ccbcf2
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff383ff3ffc3ce3c3bf0ef338fce
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 469493477
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c0e03c403000f0c0d
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 469509477
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e3038c0d00c003c03c4c32
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 469573477
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230380f100c003c03f0c3d
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 469589477
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc30338c0e3c3bc0330c8c3d3cf403c00c033003c4f32
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 533445477
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303bc0303c403000f0c32
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 8277445477
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f303bc0303c403000f0c32
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 10837445477
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ef00cc3200c003c03c400e
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 21077445477
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0ef00c0f100c003c03f0c32
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 23637445477
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc0c0cef00fcc33038c323cc803c00c033003c4f0e
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 725501477
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103034003cfcfc3fff0000c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fcccf0330c0383c0e3f0ccffcd0c0c8fccd0fc34f0cd3cf343c32
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 725509477
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3343032ff0f000f13c3340c3c0f0f0003c000c3f030fc0f0fc3c
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cff30e3c0cff0330c038330e0ccc8f332fccc8f30e
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 1109501477
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc333f3430d333403100c003c03c4c32
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 1109509477
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cc30e3c3bf333cc8fcd30c80f100c003c3334c0e
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 1109589477
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30f38c0e3c3bc3330c8cfd3ff403c00c033003c4f32
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 2453445477
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3cfcf00f130f3c3c00c303000f033c
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cccef33bc33f3c8c0e30cbc3233cbc0e
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 3733445477
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cc0c433c00c003cc0f333c
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fccef0ccc0e30c8cf2f3c8cce
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 6293445477
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0cfc33333bcf2303bcce30cbf3c03c433c00c003c3cf0cf2
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 8853445477
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c003c30f033c
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fccef0ccc0ef0c8cf2f3c8cce
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 11413445477
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0e333bc3303c4c3200c003c0cf0cf2
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 12693445477
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cccce00cc00f33c8c3203c833c00c003c03c4c0e
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 16533445477
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffccef0ccc0e33cbcf23338c32f0c40f13cf003000f033cfcf3c32
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 17813445477
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff33bc333038cf2f3c8cce30cbf3c03c433c00c003c3cf3c32
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 19093445477
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f333bcf2303bcce30cbf3c03c433c00c003c3cf0cf2
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 21653445477
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3c33f3cfcf0f033c00c003c30f0f3c
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0ccc0ef0c8cf2f3cbc0e
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 24213445477
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc0e333bc3303c4c3200c003c0cf0cf2
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 25493445477
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33c83f23fc80f100c003c0cf0c32
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 8917445477
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c003c30f033c
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cc0ef0c8cf2f3cbc33
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 11477445477
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff30c38f3230380f100c003c30c8f0e
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 21717445477
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff033c3cf0c3c00c003cf0f3f3c
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff33bc33f0fcc0ef038cf230cbc32f3c8cce
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 24277445477
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfffccc3cef0cfcf33038c323cc803c00c033003c4f0e
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 10966245477
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc8f3c00c003c30f00f1
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333c30ef3cbff23038f0e
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 18454245477
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200c003c03c4c0e
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 19094245477
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c3233cbcf23cf3f3c00c003c0cf00f1
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff33bc3330fccff
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 23766245477
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3cbc3203c4c323cc8f3c33f003c00c033030f0ffc
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffff383f303fff0ef33bc0effc8c0e3c383ce
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 148397497
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03303b00d3008003c3c703103c703c00c003c00c400d
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 148453497
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1300f40f3c300c400f103fc03ff0000c030f00cfc0003c
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0c33ce0ff38300333ff7300200ff4c3fd03ff4300e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 148477497
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3300cc0230380c300f40f1c3c703c00c003cc0c703d
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 148557497
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300300c0f300230038300e300c400f1000c03030000f000cd
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 148613497
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc400fd03cf0c031003c40ff00ffc003f0000c030300cfc0003c
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0c33ce0ff383003cc008c00e30ff40ffd33ff4300e
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 148637497
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300300f0f300230038300e300c400f1000c03030000f000fd
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 10388645497
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003c0033008c0ec00c00203c70f100c403000f303cc0c7002
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 21908645497
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4c3c00c003cc0f3c3c
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0300ffc0ef3c4c023038c03
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 23188645497
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0f13008f02c0c733100c003cc0f00f1
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f0c0f3033038f0e300cf03
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 149013497
noncomputable def c800tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc333303f0c3fc3000cc3f0300f0c33030000c030303c0c33c30
noncomputable def c800tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3c3f0f0f03c030f0cc3c000f0c03cfccc0f0f03f3c3c03c
noncomputable def c800tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c800tlll c800tllr
noncomputable def c800tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c4cc3133cf3cf3c300c4f33cfccf0333c30cf3c33ccccf00f3c
noncomputable def c800tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00d33034ccf1f33c4c00d303c7c0f130cc7c331003c40cf1
noncomputable def c800tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c800tlrl c800tlrr
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c800tll c800tlr
noncomputable def c800trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33337cccd3c337f0cd03337c0cd0c33400cd30c37c30d3033730cd
noncomputable def c800trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf20c03b3c32ccccb30f20cf3733cdcf334fccdff3373032
noncomputable def c800trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c800trll c800trlr
noncomputable def c800trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc030cc0ff0030f00f3c03ccc3830030f03b3c0e0cc3b3003
noncomputable def c800trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0f3cc33f30ffcc33c30ff0c3fcc0c30c3cc30c3cc3
noncomputable def c800trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c800trrl c800trrr
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c800t⟩
theorem c800tlll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlll.values = true := by
  decide +kernel
theorem c800tllr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tllr.values = true := by
  decide +kernel
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c800tlll c800tllr (by decide +kernel) c800tlll_closed c800tllr_closed
theorem c800tlrl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlrl.values = true := by
  decide +kernel
theorem c800tlrr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlrr.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c800tlrl c800tlrr (by decide +kernel) c800tlrl_closed c800tlrr_closed
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trll.values = true := by
  decide +kernel
theorem c800trlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trlr.values = true := by
  decide +kernel
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c800trll c800trlr (by decide +kernel) c800trll_closed c800trlr_closed
theorem c800trrl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trrl.values = true := by
  decide +kernel
theorem c800trrr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trrr.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c800trrl c800trrr (by decide +kernel) c800trrl_closed c800trrr_closed
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 149021497
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598e318d0016748d22e1b9980038d0016601c63400598e348b800000000602c53800018000000021a50059c6348b8
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118d1c54000468e281036c01d1c540000003281016748c6340059c6918d0036c0000a0400051ca281
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a3a3b364002d231a4d000b1a469340028e31a4d6d8a000e874000468e535037201c6934002c631a4d
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a0002c8c002c6349ba000b48d26e80dc80749ba6d8a0000e08002800040e000b1a3a6a80028e349ba
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759725413) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86198037) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa46918d071a00748d2348c63188e3100e31a380018000), (unpackWindows 6 3 5 0xdc81b6001adb140028000), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759725413) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86198037) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 149029497
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32816d0a000e474003baf18c8001a393af400da0000281000f275e2a0003c6318c800000000602853800018000000021a50003de318c8
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a000288c0005e32382000a00010380da00727166d0a0000e080003aea382000178c64740003af191d0001275d4d40004632382
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73603357) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x93ae01c9d78de318c6239380018000), (unpackWindows 4 3 5 0x3680035b428000), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73603357) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 149101497
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf033cccf0f3cc0f0c3c00c3c3000f3c3c
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc7cf103c70f133c43f1
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0efff4c32303b3fd33f7cfd0ff4ffd
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0cc03f338fceff3bc03
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 149997497
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300cc32303830303340f1c3c703c00c003cc0c70cd
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 150053497
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff10ffc0003c000c033f003fc00f3c
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30ff3830030cf0c300e03ff4cffdcc0c833ce
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 150077497
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3300cc3230383c303f40f1c3c703c00c003cc0c70fd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 150093497
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f100cf3033c300c4003cc00f03330000c30030cccc0c03c
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c30f300e303383003333373032300340ccdc3334300e
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 150157497
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c4c03c030f33330000c03330000f0cc3c
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f33030c00f300300c0c330eccc38300e333373032cc038c0ce
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 150173497
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f7c031003c7f33ccccf0f33c300c7303cfccc0003ccccc00030cc0c033303ccc0333c
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30cf0033c30fc0ce0c038c0ce0c00ffcfdcf3f4fcfdf33f7c0fd033f4ccfd0f3f73032
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 150213497
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd03cf0c031003c40ff00ffc003f0000c033300cfc0003c
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c3fc30cf383fce0c00f30320c0380ffd333f4c3fd33ff4c0ce
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 150237497
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c03c3cc0c8300e3033800f1003f4003c000c03330300c40cfd
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 3990245497
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f0f303103c703c00c303000f0c3c
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf300fc03033cc0ef3c4c32003bc0e
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 11670245497
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcc0cc030c0cf0330c80f1c3c703c00c003cc0c4c0e
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 212237497
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0cc030c0cc0e030b0c23c3b00203c40cd3cc003030c033000f3302
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 212293497
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0b0c20fc40fdc00803c0cf0f3000c0c300fc00f1
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc33f38c033c0f0ce333b30ec038c0e3c3b3ce
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 212317497
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc033c0cf0ec308c0e033b00203c40fd3cc003030c033000f3302
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 212485497
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c00e303b00200c003c03c4c02
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 213013497
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7e2290294adc803f150294adc87e2290000adc8001f802b6cac4001f852b6cac403f150014adc8000000000a7940000066d8a79400000db36c180000000000018003f0700000180000001db6c18000000b6d8a794
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x3f115295b6250000056d9b63d00000b6d83281001f800003b1d03f110015b62503f11000764ec00000000032810000f00076de003f155294adc80000f52b6cde003f1152b6c4ec0000066d83281
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2218991943986632) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xc45320014a56e7e2b20014a56e001f856d9b8b2001f800edb8b27e2b20000a56ec45320000050e00005db36c50e001f800000382001f80295b655001f85295b655000050000050e000051db6c50e
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x3f155295b9337e2290000395b7e2290295b93303f150295b9337e2295295b9330000fdb36cc2b0000f1db6cc2b7e2b25294a56e7e2b20294a56ec45325294a56e0000f00000c2b03f150015b933
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3453780814505326) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 15578685) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xedb56d9b5295b0295b0015b000761db6cdb36c52b6c5294a0294a0014a0000a0000300000), (unpackWindows 6 4 5 0x1f803f1503f110000f7e22900000), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 3) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 3) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 3) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2218991943986632) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 3) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 3) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 3) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3453780814505326) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 3) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 15578685) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 213021497
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc703c00c0c3000f3c3c
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3c8c0e300f032c3c40cdc334cf2
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 213029497
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0cd3ffc0f3f0cffc0003c3f3c33f303c3c00c30000c33030cf0c333f0
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030f00c3c0e0fcc8300e03c38cc320ccc83fcd0cf34cfcd300c8cf32
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 213037497
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033703c00c0c3000f0c3c
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cc0303cb0f2303bc03
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 213093497
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd000f00f3c003c403f00cfc03330000c330300fcc00ff0
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c3fc333f383fce0c00cccce30f38300e03ff4c0323033833ce
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 213101497
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0033ccc3c333303ccc33cf03f0c03c30cf0c33030000c030303c0c03330
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f403fd033f4c0fd0c3f4ccfd0ffc433f103fc400f103cf03f3c00fc400fd
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c823tll c823tlr
noncomputable def c823trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033830cef0c383c0e30c38c0ce3303bc00e0c038c332300c8cc323003bcc0e
noncomputable def c823trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0cf3c30f30c30c33c30cfcc30c00c33ce3cf383cce3333bccce3f3383c03
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trl.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trr.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 213829497
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c833203340f10fc43cd00f0cf03fc0f3000c0c3003c033c
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3300f3ce3f38f03c33b30e3c3b00ec3cb3f23038cce
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 213837497
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2c0cb33203340f10fc43cd00f03f03fc0f3000c0c3033c033c
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc33c0ccc3300f3ce3f38303c33b30e3c3b00e0fcb3f23038cce
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 213893497
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cb33203f40f10fc43fd00f03f03fc0f3000c0c3033c033c
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0cc03cf38fce3c0cf0ec338c0ecfcb00ecc38cce
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 213909497
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cb33203f40f10fc43fd00f03f03fc0f3000c0c3033c033c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3300f3ce3f38f03c33b30e3c3b00e0fcb3f23038cce
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 213917497
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203c43fdc0c8ff000c033033c003c
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc033c0c0cecfc8c0e3c383ce
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 214085497
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f38c03303b3f23fc8f0ec3cb032ccc803c00c033003c4cf2
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 214309497
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2003b0320ccb33200f00f100c0c303cc00cd
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf03030ccc33c3b0ce303830ecc38c03
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 214317497
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80cdc0cb3323cc003c00c0c300cc00f1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c3033c0ccc3033b0ce303b30e3c38c03
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 214373497
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccb0f20fc40fdc0c803c0cf0f3000c0c300fc00f1
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc33f38c033c0f0ce333b30ec038c0e3c3b3ce
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 214389497
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c0cb332c3c803c03c433000c0c303cc00fd
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3300cf03330f0ce0f38f0e303b30e033b3ce
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 214397497
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80fdc0cb3323cc003c00c0c300cc00f1
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf03330c3c3033b0ce303b30e3c38c03
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 469021497
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00f003103c7cf000c3c30fcc3ff0
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cf0e300cf323334fcd30c8c0e
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 469109497
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03c403d30f4c3c00c033000f0f3c
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cf03fc0cc033038f0e033bc03
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 467517497
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf4003d300f4033d30cf00331000c0003c300f000f1
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f30c30330c3cc3cc00c00c30f308300e0c00c30c3
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 467677497
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc33c0c0c33c38cc23038c030cf403dc0f433100c003c03c733d
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 467837497
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0803d03f4cc200f033100c0c303cc00f1
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03030f0ce303b30e3c3b3ce
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 9555845497
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c003c00c4c02
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 15956485497
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300c0f100c003c30c7c02
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 15958085497
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1f0c80f130c7c3133c433c3cf0c3c00c003cf0f3f3c
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffc03330fccef038cce300fcc3
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 23636965497
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e03c40f23038c3c00c033000f0f3c
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fff03300fc033c0fcc3
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 726101497
noncomputable def c844tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c3c330f3003cfc3c0003c030f0c330f0cc00330000c0f030c0cc0f0f0
noncomputable def c844tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c7ccf1c03c40cf1c33c40031c00c4fc3c0f0f33c3cff0f000f1
noncomputable def c844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248892) c844tll c844tlr
noncomputable def c844trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cdfcf3433cd0c33730cdccf34c00d30337fcf1cf3c4fcf1c0037c0cd
noncomputable def c844trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff3330c0cc3333ccccff30e0033b330e0c038330e3cc3b00ce
noncomputable def c844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c844trl c844trr
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c844t⟩
theorem c844tll_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tll.values = true := by
  decide +kernel
theorem c844tlr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tlr.values = true := by
  decide +kernel
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248892) c844tll c844tlr (by decide +kernel) c844tll_closed c844tlr_closed
theorem c844trl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844trl.values = true := by
  decide +kernel
theorem c844trr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844trr.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c844trl c844trr (by decide +kernel) c844trl_closed c844trr_closed
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 723253497
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33038ccdf334c33fcf033c3cf003c00c3c30f0f00f1
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part171
