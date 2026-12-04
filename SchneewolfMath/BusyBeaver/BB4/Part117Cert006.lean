import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c727M : Machine 4 := unpackMachine4 7717345597
noncomputable def c727tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc03ff00cfc0fcf0ff3c0f3f0fc3c030f03c3c3f030000c0303000cc03cf0
noncomputable def c727tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334f0cd00307f3fcffff00cc1fc3f03f3cffcf0333cfffc3f03cfccf3fcfc
noncomputable def c727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c727tll c727tlr
noncomputable def c727trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f8033e0ffc83cf20cfc8003e03cc8ffcd00cc80fcd0cf34f3cd0ff3430f2
noncomputable def c727trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3c0ccf3fff8f0cf3f33cf0fe3f3f83f3e3ccf80f3e3fcf8f3fe
noncomputable def c727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c727trl c727trr
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c727t⟩
theorem c727tll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tll.values = true := by
  decide +kernel
theorem c727tlr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlr.values = true := by
  decide +kernel
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c727tll c727tlr (by decide +kernel) c727tll_closed c727tlr_closed
theorem c727trl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trl.values = true := by
  decide +kernel
theorem c727trr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trr.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c727trl c727trr (by decide +kernel) c727trl_closed c727trr_closed
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 20517345597
noncomputable def c728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc03fc03ff0fc0f0f0f0000c03030fc0c033f0
noncomputable def c728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd03f0400cd3c337fffc0cff3f3fc0fff000c1
noncomputable def c728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c728tll c728tlr
noncomputable def c728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e000f8f03e0ccf833f200cc80f320c3c83ff2
noncomputable def c728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff00ffcf3ff03ffcfffe00ff8f3fe03ff8f0ff
noncomputable def c728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c728trl c728trr
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c728t⟩
theorem c728tll_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tll.values = true := by
  decide +kernel
theorem c728tlr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tlr.values = true := by
  decide +kernel
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c728tll c728tlr (by decide +kernel) c728tll_closed c728tlr_closed
theorem c728trl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trl.values = true := by
  decide +kernel
theorem c728trr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trr.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c728trl c728trr (by decide +kernel) c728trl_closed c728trr_closed
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 101505257
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370c13307cc1c03000100c303030c00c1
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f03e300ccc33ccbf3200c8332ccc803e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 101505277
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdc0300c100c303030c30c1
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c0f8c03330ff320ccb3323cc803e
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 101505297
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3000ccc3fccb3323cc803ec3370c1033700c00c0c300304332
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 101505357
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc103340c1c304cc1c030c0100c303030c3c01
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f03e300ccc33ccbf32c0c8332ccc803e
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 101505397
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdc0300c100c303030c30c1
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330c03eccc8f32fccb03e
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 101505457
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370c13307cc1c0f0c0100c303030c00c1
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f03e300ccc33ccbf32c0c8332ccc803e
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 101505477
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdc0f00c100c303030c30c1
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c0fbc03330ff320ccb3323cc803e
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 101505497
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc304cc1f30703c00c303030c00c1
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c0f8c03330ff320ccb3323cc803e
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 101505597
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c33200f80c100c0c30c0f00cd
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 165505217
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cdc33403203070c100c0c30c00700d
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330ff320ccb3323cc803e
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 229505217
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc300f8f32fccb03e0cc80cdc3340c100c0c30c307332
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 1573505217
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f00f00f8f32fcc8cc30cc80cdc3340c100c0c30c307332
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 2853505217
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cd00c80c100c0c3000070c1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f300ccc3f30c0033ccbf3200fb003
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 4133505217
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c3340320ccb0c100c0c3003040cd
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc3f30f003fcc803e000cc03
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 7973505217
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c03e330c0cd00c0c300304332
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 14373505217
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f00f8f32fcc8cc30cc80cdc3340c100c0c30c307332
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 15653505217
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cdc0c80c100c0c3030070c1
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f300ccc3f30c0033ccbf3200fb003
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 16933505217
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c334c320ccb0c100c0c3003040cd
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f003fcc803e000fc03
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 20773505217
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f0c03e330f03f0f340c10334cf000c0c303fc0332
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 22053505217
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cc103370c100c0c300304cc1
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30c03eccc8f32fccb03e
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 421505257
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c33200f80c100c0c300c300cd
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 421505297
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ff00c30f3000c0c300cc0cf0
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c33e0f3433200f80c3
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 421505357
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1003030c0004cf000c0c303cc0ff0
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c03e0f340320cc833e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 421505397
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3000ccc300f83cd0cc833e0304ff00c30f3000c0c3033c00cd
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 421505457
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1ccf0f3c00c0c300cf3f3c
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc300fb03e330cf32c334332cccbf32
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 421505597
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c0c3330c03e0f343320cf80c13fc033c3cc003030c033033c00cd
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 3173505217
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c03e330c0cd00c0c300304332
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 4453505217
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8032c0c8332c3040cd00c0c3003070cd
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f3c3f00f303c30f330fcc3c3c803e300c00f
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 8293505217
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c30f0cf833200f8cc30334ff00304f3000c0c3033c03cd
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 15973505217
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80cdc334332c304cc100c0c300307cc1
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccc3fcc803ec0fbcc3
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 17253505217
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0cfccc300fbc0330ffc320cc80c100c0c300334cf2
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 22373505217
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33f0cf833200f8cc30334ff00304f3000c0c3033c03cd
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 741505257
noncomputable def c761tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33ff0f033ccc33c3cf000c0c30f0c0ff0
noncomputable def c761tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cd03070c1c0370cd
noncomputable def c761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c761tll c761tlr
noncomputable def c761trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3eccc8f32fccbc32ff3403230c8332
noncomputable def c761trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33ccf8f3efcfbc33
noncomputable def c761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c761trl c761trr
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761tll_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tll.values = true := by
  decide +kernel
theorem c761tlr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tlr.values = true := by
  decide +kernel
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c761tll c761tlr (by decide +kernel) c761tll_closed c761tlr_closed
theorem c761trl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761trl.values = true := by
  decide +kernel
theorem c761trr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761trr.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c761trl c761trr (by decide +kernel) c761trl_closed c761trr_closed
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 741505277
noncomputable def c762tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c762tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf3370c13f33fcc03040cd
noncomputable def c762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c762tll c762tlr
noncomputable def c762trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf3200fb03e0ccb3323f37fcdc0c8f32
noncomputable def c762trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c762trl c762trr
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762tll_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tll.values = true := by
  decide +kernel
theorem c762tlr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tlr.values = true := by
  decide +kernel
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c762tll c762tlr (by decide +kernel) c762tll_closed c762tlr_closed
theorem c762trl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762trl.values = true := by
  decide +kernel
theorem c762trr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762trr.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c762trl c762trr (by decide +kernel) c762trl_closed c762trr_closed
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 741505297
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc803ec3370c10337c0c00c0c300304332
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 741505457
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc3fc3ff0f0f0cf000c0c30f0c3cf0
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337c0df0040c1c3040cd
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3ccbf3200f83323f37fcdc0cb332
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff3e0cfb33e3cf8c33
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 741505477
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0307cfcfff00cdffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fffbf3ef3fbc330cf803ef0fbc323f37fcd0cc8f3e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 805505217
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3337ff00307c0d33c3cf000c0c30f0c0ff0
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc33e3cf8cf30cc803e0f34fcdff34c3e
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 869505237
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300cf030ff0ffc000cf0c0cf000c303030c3cf0
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c13307cc1cf33fccc333ccc0f300c1
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb3323ccbf323f37fcdf3343cdcf34332
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fcfbcfe0cfb33e3cfbffe
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 869505257
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33ff0f033ccc33c3cf000c0c30f0c0ff0
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03070c1c034ccd
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c768tll c768tlr
noncomputable def c768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf3200fbc3e0ccb33200c8c32f0c8f32
noncomputable def c768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fff8c333cfbf3ef3fbc33
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768trl.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768trr.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 869505277
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cdff300c1c304ccd
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfb03ef0f833e3ccbf32f0c8332ccc803e
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fff8c33c3fbcfecffbc33
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 869505337
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff33f0cf333c0c0030c0c3c30ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cff3e0cf8f3ef3f803eff343320f340cd3337ccd3f37c3e
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 869505357
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df037fccf033f0cf3300c1
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbfcd0cc83cd0334ccdf334fcd
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3ef0f833e3cfbcfe
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 869505377
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0307cccff300cdffc3cf03fc3c3000c0c3033c3c0c
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff8c3ef0f83323f37fcd00f833e
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 869505437
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337ffcf0f3cfc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff803ef0fbfcd0f34fcd0cc833e
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 869505457
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3ff0f0f3cfc33c3cf000c0c30f0c0ff0
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03070c1f034ccd
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3eccc8f32c0cbc320ccbf32
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fff8c333cfbf3ef3fbc33
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 869505477
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0307cfcfff00cdffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fffbf3ef3fbc330cf803ef0fbc323f37fcd0cc8f3e
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 869505537
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0fc0ff0ffc0cf000c0c30f0c3cf0
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fc03f0cfcf3f0ffc
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f833200f8fcd3337ccd0f37fcd
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfcfe3cfbf3e03f83fe
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 869505557
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337ffcf0f3cfc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff803ef0fbfcd0f34fcd0cc833e
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 869505577
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0307cfcfff00cdffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33ff8cfef3fbffe3cfbc3e0cf83323f37fcd00fbf3e
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 2213505217
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c100c303030c30c1
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3cc03eccc8f32fccb03e
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 3493505217
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cd00c80c100c0c30c0070c1
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc333ccbf3200fbc33
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 4773505217
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb0cdc0cb0c100c0c3003040cd
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc333ccbf3200fbc33
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 16293505217
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cdc0c80c100c0c30f0070c1
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc333ccbf3200fbc33
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 17573505217
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03ef0cccf30337c3200c0c300304332
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 1061505277
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103373cc3f300c103330cc00c0c3030303cc
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf33cc803ec0c8332ccc80fe
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 1061505477
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340cd3337ffcf3f03fc0307c3c3fc3ff033c003030c3c30f3c0cfc
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfc3333ccffe33fbcfefff8f3ef0f833e0cc8fcdff37c3200fbf3e
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 1189505257
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8c32f0cb0cdc0340cd00c80c1f333001f03003030c0c0c33330c1
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fffb3fe3ff8c33f3fb0fe33f803e3ccbf3203f83fe
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 1189505277
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80cdc334332f3300c100c0c3033330c1
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fefcc803ec0fb3fe
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 1189505457
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340cd33f0ffc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8f3e0ff833200f8fcdf3343cdff34c3e
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 1189505477
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340cd3337ffcf3f0ffc0307c3c3fc3ff033c003030c3c30f3c0cfc
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfc3333cc3fe33fbcfefff8f3ef0f833e0cc8fcdff37c3200fbf3e
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 8933505217
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff300f83cd0cc833e0304cf03fc033000c0c303cc00cd
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 101825297
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1478c8065040003b19011601d24f2565807493c0000000c8040000e8f1805ca000010300458000180000000006020830000180459600006017280e8f6a0
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22e4000e14ecb900038535cac3a3d6da50400747da94100000c0e08b000058e00083a3d63acb951edb41822c000e8b48b951edb41000800016380000074792
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536885805) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a3c0018000), (unpackWindows 10 3 5 0x172b4116b2e445c97284acb011728200020000), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536885805) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 165825297
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c1c0000c3400200039250113535570000000032010001268c8040448072834011355ca0d00000e4d1800000000060004480001800000b93460004480d55c0
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x898000374b22606aadd2c00055726922260001aae88981aa6aba000839352380022e4d48e4c1c0354cb530754d532d000800012380000072692
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 564836645) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1535406ad57200e4b9347269aab354c00180018000), (unpackWindows 4 3 5 0x226002240020000), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 564836645) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 229825297
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e384d2e0043807072c010f34c1cb00000e0b180000000006000438000180730e0000600000260b180
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b98000e07400041632010008000e075cc3cd3074c010e984d2e1cc3a6134b8730e01c1d300000003201
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1976639239352) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b98384ce980000070592000134c16480020e0b38e3b9909a6074002000038e3b980000e38002260b38e
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61dd09a590d877000364321dd09a590d8774d309b221dc01c26c987700709b221dd34c26c88770003643
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023852753830) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 606509085) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x26131c2734c0038260b1c1709a40018000), (unpackWindows 7 3 5 0xc3b88771dcc730e021c0020000), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1976639239352) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023852753830) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 606509085) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 421825297
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf04330c003040cf0000c030300ccc0300c
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330cc0033030c00fe033340332000f80cfe
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 485825297
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3403c1003343f010c004330100304330c0ffc0300c033c000300c0c030f00cfc03f0c
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfc33330cc3c33000c00fe033f8c0c333fc8ccf230fc80f32300c80332303c8003e
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 1061825297
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0400cd0cc303f0c0030433f00ffc030f0000c03030033c0300c
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fccc033303ccccf3000f800fe03f34033203cc80cfe
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 15397825397
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c10cc043f0c0c0043f010c03033f00ffc030f0000c03030033c0330c
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f003f8cff2000f80cfe333c80f32303c8c03200f340fcd00cc8c3f2
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 421825497
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcc33c00cf0c3003f80332000f80cfe00f04333c003040cf0000c030300c0f000cd
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 485825497
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3400c100f04300d033c0303c000c030300ccc0333c
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc3033f8f0033c30c0c3e033340332000f800fe
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 549825497
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0033c03cf03f3c030f0000c030303c0c0f0f0
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0030403c100334333c0ffc0fff00c0f03f3c
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333e000f8303e00cf803320cf340fcd0ff340f32
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cfcc33cf0cf0030fcf800fe033f8f0c3
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 805825497
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc03ff00cfc0fcf0ff3c0f3f0fc3c3ff303c3c3f030000c03030fccc00cf0
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc334fccd00337f30dffc34f0cd00f07f00100304333cfffc0303c0fcf3f00d
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f8fc3e000f8033203cc8f03efff343fcd3ff37f3cd0cf34f3cd03f37c032
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccfff33c3cc0cfe3c0ccfcf3ffcf83f3e3fcfbf33e0ccf8f33e03cf800fe
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261182) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261182) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 1125825497
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0033430cd00304333c0fcf003c10ffc03cf00cfc030f0000c03030033c0303c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccfff33c3cc0cfe3c0ccfcf303cf8003e00cf8033203f343fcd03cc800fe
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 16677825597
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030f0cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340c10f040cdf3f0ffc3cf3f3c33f3ffc
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03fbc3e0cf8f3e0cc803e0f34fcdff34c3e
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff80fff3f83fe3ff8cff
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 37985217
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0cf80cd0f3433233c0ff000c0c303cc00c1
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 102305257
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c0332000f800c1000c0303000c3000cd
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 102305277
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc300f0c0332003c8003e0033000c1000c0303000c3000cd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 102305297
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30330c0332000f8000300c3000c1000c030300003000cd
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 102305397
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c33e000c33203343cd00f830c3fc000c3cc003030c033033c00c1
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 102305437
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc80cd0f3403e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 230305217
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80c30f3433200f8ff00304f3000c0c3033c00cd
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 2854305217
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c003e0330c00cd000c03030003040332
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 4134305217
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0033c003e0330c03c3003340332000c030300030400f2
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 7974305217
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0cf833200f80c30334ff00304f3000c0c3033c03cd
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 14374305217
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf833200f80c30334ff00304f3000c0c3033c03cd
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 15654305217
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x34dc96b5ad6d0000000000320134dc900dad6d034dc9000036d034dc90006d6d034dc91b5ad6d0000d900db46c0000d91b5b46c034dc90000018000000000001800008900000180000d9000746c0000d96b5b46c0
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd31b68d751000d36b68d751000d300003751000db1b5b482d000db6b5b482d000d300e8d75101a6e6b5ada25000db0007482d01a6e00dada2501a6e00003a2501a6e0006da2501a6e1b5ada25000db00db482d
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 17179884069) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd3000745ba000d300db45ba01a6e1b5b44b601a6e000744b601a6e00db44b601a6e6b5b44b60000000074592000001d1b4b9a000040000048e000061b68da65000066b68da6501a6e0000048e000006d1b4b9a
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x61d1b49df000066d1b49df0000600e8bdcf000061b68bdcf000066b68bdcf0000000e8b30300000a3697303000061b690cee000d36b5b45ba0000600e90cee000066b690cee00006000749af
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 906697065914) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25785064037) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x6d1b41d1b46b5b41b5b400db4000746b68d1b68d00e8d6b5ad1b5ad00dad0006d0000300000), (unpackWindows 5 4 5 0xd301a6e000060000400000), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 3) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 3) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 3) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 17179884069) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 3) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 3) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 3) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 906697065914) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 3) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25785064037) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 22054305217
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf833200f80c30334ff00304f3000c0c3033c03cd
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 422305217
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030c33203343cd00f8cf03fc033000c0c303cc00c1
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 742305257
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cd00ccbc0c1c0304c0c100334f30cfcc30330c000c03030ccc3000c1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33cc3cf3cf3cc0cf3c33cc003e30ccbc332c00f8ccf3
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 742305437
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc803e0cf83cd03040cd3334fcd
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 870305217
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f833e3cf833233343cd3f3403e
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 3494305217
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c332000fb0332c0334033230cc8c0c1f030400c1000c03030c030400cd
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30fff3cc330fccc3c3cf3cf3ccccf3033cf0cf3f33ccfcf3
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 15014305217
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cf80f330fc33233343cd3f3403e
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 1062305437
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfcf3f0f3cffc0c3cf0f3f3c
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c823tll c823tlr
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0fe0ff8f3e00f833efcfbfcd0f34fcd33340c10f040cdf334332
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1062305457
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc13c0343cfc00fc030fc00304ff300c3c0f030000c030303ccc03cf0
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe033cc3c3e000f8303e00cf803cd00cc830cd3fc3400cd0f3340f32
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 1062305477
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8000e49400000032010000d38c805378bdef7c8012a37bdf20895bdef7c8012af7bdf208958def7c84de2000df20895806f7c801123936e7000000001800112000060000049a71800112f936e713788def7c8
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e4d3830112f7c97780000e4d383226ef7ca2d80023df2aa6226e01ca2d80448df25de000001c9a48002000048e0009269d23889bbdef9450112f7be4b489b806f9450008f7be5540003df2692
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18402441517) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ef900727bde37bc037be4d1c9b269c0018000), (unpackWindows 4 3 5 0x226e02240020000), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18402441517) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 1126305257
noncomputable def c826tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc80404ab57283483aad5ca0d004a8072834000000006000448000180839200006020ea8072834
noncomputable def c826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac1d26ae555d5849ab749000926ae555d5800037490008000e496b0700039252560000dd2495849ab749
noncomputable def c826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77230593) c826tll c826tlr
noncomputable def c826trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x256001c9aeab070e4daaeac1cb936ab80020e4da9eac1c000123800000726920000d5c9a480022e4da9e
noncomputable def c826trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83aab93570e0ea8e4d5c3012ab93570c0002e4d3832560d5c9ae9d5835726ba00003934e0c04a8e4d5c3
noncomputable def c826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016487614138) c826trl c826trr
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5c80392e4d1c9b26ac0018000), (unpackWindows 7 3 5 0x1075404abab0256158380020000), c826t⟩
theorem c826tll_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tll.values = true := by
  decide +kernel
theorem c826tlr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tlr.values = true := by
  decide +kernel
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77230593) c826tll c826tlr (by decide +kernel) c826tll_closed c826tlr_closed
theorem c826trl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trl.values = true := by
  decide +kernel
theorem c826trr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trr.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016487614138) c826trl c826trr (by decide +kernel) c826trl_closed c826trr_closed
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 1126305277
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c803320033403cd03f343f0c00304300c000c030300cc3003c1
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc0cfe0c3cc0cf333fc8003e303c8ccf230fc800fe
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 1126305437
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff0cfcf3f0f3c30f3c3cfcf0ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0fe0ff8f3e00f833efcfbfcd0f34fcd33340c10f040cdf334332
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 1126305497
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd0c33403cd00f043f3c0030400cd0c0f033f00ffc030f0000c030300f3c0333c
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccfff3033ccf0333c3ccfcf3003f8033e03cf80f320ff340332000f80cfe
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 99273237
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc103c30f000c303030c0c0c
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f30300fb03e3f040cdc3340fe
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 99433257
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e03370cd00080fe
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 99593257
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c1c3c0c0c00c0c3003c0001
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f303000803e3f040cdc3340fe
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 99753257
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e03370cd00080fe
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 99913257
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c0030c0f30300f80fe03370cd000b0fe
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 100233257
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f0700103070c103c30f000c303030c0c0c
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c0fec3f8303000803e3f040cdc33703e
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 100393257
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c1c3c0c0c00c0c3003c0001
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f303000803e3f040cdc3340fe
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 100553257
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c0fec3f8303300803ec334002c00b03e
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 100713257
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0030c0f30303fb0fec33400200f8003
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 101033257
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e03370cd00c80fe
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 101193257
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04c0103070c1c3c0c0c00c0c3003c3001
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f303c0c803e03370cd00c80fe
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
