import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part063
noncomputable def c88M : Machine 4 := unpackMachine4 79589527
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc70310cf00fc0ff03c0cf000c00000300c30003c
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf103370cd03c70f1ccc4f31fcc4cf1
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fcc8cf2f3c8332cccbfcdcf34fcd30c8f32
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f303030f0c33c3bf0ef03830ecc3b003
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 79589547
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccd033c4ccf1003340031300c7003c000030000c0cf0c0f1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c33330c330eccc38c0030cccb33320c0cb303200ccb300e
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 79589587
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40fc0ff00310f0003c0000300030033c
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3334cf1ccc40f1c3c7cf1
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf23fc8c0eccc8f32cf34c320ccbf32
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f003cc38f0efc3b303
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 143589207
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c4f0f1fc3c430f1000000031c00c730f1
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x337fcf1c00373cf1333c7ccf10f3c4fcf1
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c91tll c91tlr
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030fc0033030cf30e0cc3b330efcc38f00e30ccbc33200cc8c032f00c83032c0ccbf00e
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 207589207
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c4c0f1f03c400f1000000031c00c700f1
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0337fcf1003373cf1333c7ccf10f3c4fcf1
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03bc332c003b0332c00c8303200cc8c332
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030cc0033030ff30e0cc3b330e3cc380003
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1551589207
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c400cd0f3c73cf13f3c70cf1333c70031000000031033c7ccf1
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030f000f3cc3bf30e3030fc3320cc3b03320c0c8033230ccb330e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 14351589207
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf133000310000c003c03031
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80cdc03430dcc370cd
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e303bc0e0c38f32f0c8332cccbf32
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f030f0c300fc303fc38003c00f303
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 399589207
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cc0e0cc8f323c3803200340cd00c40003000f0003c4c32
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 463589207
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3230c83cd3f37c320334f3103c4c3100000310cc4ccd
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c3c00f303c30cc0e0c38ff233cbcf2ffc8f0e
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 527589207
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33038f0ec00cc320cc80f100000310334f32
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1871589207
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf03c30cc033c3b003cc0cf3230c833203c40000c000310334c0e
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 8271589207
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c0f0c3300cf0ec00f3033cc8c320cc80f100000310334c0e
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 14671589207
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200340cd00c80310000c003c000f1
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0cf03c30f0033cc8c0e3c38c03
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 21071589207
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc83cd30c83320cc40f100000c000c40cd
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03c30f3c3c00cc033fc8c0e3c3b303
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 719589227
noncomputable def c102tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc03c000c0c30030000030003003300
noncomputable def c102tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccf00fc00030c0c
noncomputable def c102tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c102tlll c102tllr
noncomputable def c102tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c73ccc330ccc0f30fcc
noncomputable def c102tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7f310cc73313cc40f1
noncomputable def c102tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c102tlrl c102tlrr
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c102tll c102tlr
noncomputable def c102trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340cdc03430dcc370cd
noncomputable def c102trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0323f37fcd00c8c32
noncomputable def c102trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c102trll c102trlr
noncomputable def c102trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef038ff2fcc8cf2f3cbff2
noncomputable def c102trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf3333c3bf0ec0cc0f3
noncomputable def c102trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c102trrl c102trrr
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tlll_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlll.values = true := by
  decide +kernel
theorem c102tllr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tllr.values = true := by
  decide +kernel
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c102tlll c102tllr (by decide +kernel) c102tlll_closed c102tllr_closed
theorem c102tlrl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlrl.values = true := by
  decide +kernel
theorem c102tlrr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlrr.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c102tlrl c102tlrr (by decide +kernel) c102tlrl_closed c102tlrr_closed
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trll_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trll.values = true := by
  decide +kernel
theorem c102trlr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trlr.values = true := by
  decide +kernel
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c102trll c102trlr (by decide +kernel) c102trll_closed c102trlr_closed
theorem c102trrl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trrl.values = true := by
  decide +kernel
theorem c102trrr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trrr.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c102trrl c102trrr (by decide +kernel) c102trrl_closed c102trrr_closed
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 719589247
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x334c0cd033c4ccf1300340031300c7300c000033000ccc30c0f1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ccccf30cc3b330e300cc3332ccccb303233334303200ccb300e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 719589267
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb815f7aa0172db000000022810000b81ca04b8a8000b2c00000000401f8480001007e1a00004031ea805cb6c
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc56c0000e0b1ea80537d9f7aa014df67dea8b9b83dabf0000b8d4b8a8b9b83dc7aa2e6e0f4b8a80077d9
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953863769637) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf7bdcdc3d58b8f7370f56c7bdcdc3d5bd578002c4e000a000162b1578000c1e000a05c307805c7370f56
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf7bc2e6eb0cb8f0b9bac3c7bc2e6eb0eafc000068bf55e017378bd5b00029f2abf0000120c05c000bac3
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3390742842850) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1508226) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2e0b9b02e0002c0010000), (unpackWindows 12 3 5 0xf7bd8f78b8f55f80171ef571ea9715f55f8abc0028000), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953863769637) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3390742842850) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1508226) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 719589287
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13c30031c0c4cc00000c003c00c0c
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdcc340cdc33700d33c7cf1003430d
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0eccc8f32fccbc3200cb03230c8332
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cff0e0c3b30e3c3b033
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 719589327
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031c030c0c3c30f003300c000003000f00000c
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc340cd3037c0d0c37cf100370f1f0c40f133c700d
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00eccc8f32fcc8c32f0c80323337ccdc0c8332
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf3333c3bf0ef03830ecc38033
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 719589347
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13c30031c0c4cc00000c003c00c0c
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdcc340cdc33700d33c7cf1003430d
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0eccc8f32fccbc3200cb03230c8332
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cff0e0c3b30e3c3b033
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 719589367
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f13300c0c0000c003c00f0c
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd0c3730df3c400dc0340cd
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03800ec038c0eccc8f3230cbc320ccbf32
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33303cc033cc38f0efc3b033
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 719589427
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c40f130f0f3c00c7f003303c000000c003c03cc0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d033430dcc34f0dc034c0d33c7cf10037c0d
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00eccc8f32fcc8c32f0c80323337ccdc0c8332
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf3333c3bf0ef03830ecc38033
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 719589447
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e303cc03320c0cbf0320cc380cf100334003100003303c3c0c4f0cd
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 719589467
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c40cf1c33c4003100000303ccc0f30031
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33700cd0c337fcf10f3c73cf13f3c400cd
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38030ec0c38c3323c0c80332c0ccbc332
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cf00f3303cff30e0cc3b330e3cc3800f3
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 719589487
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f3c30f3c3cfcf3f003303c000000c003c03cc0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334f0d0c3730dfc3700d3037cf1c3c4cf10037c0d
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800e3ccbf32c03bc320ccb032f33403230cb332
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cfcf3cccff3303cf033f0cff0ecc38f0e00cc333
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 719589527
noncomputable def c113tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff033c03f00cc00000c003c003c0
noncomputable def c113tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc73fc3ff0cfc3cf00fcc3f03fc
noncomputable def c113tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c113tlll c113tllr
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337f0d033730dc03430d3c37cf1c3c4cf1fcc4331ccc4f3103c400d
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f320ccb332fcc8c3200cb0323f37ccd0f373cdff37c32
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf333c0cc33303cff0ecc38f0ef03800ec038c0e0c38033
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tlll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlll.values = true := by
  decide +kernel
theorem c113tllr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tllr.values = true := by
  decide +kernel
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c113tlll c113tllr (by decide +kernel) c113tlll_closed c113tllr_closed
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 719589547
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf0031c0c4cc00000c003c00c3c
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdcc340cdc33700d33c7cf1003430d
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0eccc8f32fccbc3200cb03230c8332
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cff0e0c3b30e3c3b033
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 783589207
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c4ccf1f33c43cf10c0c40cf1000000031c00c70cf1
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb30cd0c0c8f0320033700cdff3c4300dcc03430cd
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c38030ec0c38c30ec0038c00e30ccbc3320003bc00e
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3003cf00f3303cc0033ccc38f30efcc3b0033
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 847589207
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303203334cccd0c0c800cd000000031033c4c0cd
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc033303cc330e0cccb3332cc03b330e
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 2191589207
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1cc0c40cf1c33c7003100000c000000c43031
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032c033430cdcc337fcf10f3c73cf13f3c400cd
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ec0c38c30ef0c3bc33200ccb033230cc8030e
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03fc0f30c03f00f33cc3bf30e003ccc0f3
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 14991589207
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130340f1c3c4cf1f3000310003c00fc03031
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c320ccb332c334ccd3c37f0d0337ccd
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cff0e00cf0330c3b30ec038c0ef038f0e
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3f03cf0f3ccccf33fccccf3
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1039589207
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc830d03340310000cc03f000f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e0cc8f32303b033
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 2383589207
noncomputable def c120tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2df54025297282df540012972805f54025297282df540000972800000000001002df540000010005f540000972805f5400129728
noncomputable def c120tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x54ab31bc9000004ab31bb10000500131bc900000565472812df544a529728000000000228100000025472810000000009515
noncomputable def c120tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 104815628818216) c120tlll c120tllr
noncomputable def c120tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4a55955d016fa4a52eed1000050255955d016fa0252eed1002fa0012eed1016fa0012eed1002fa0252eed1002fa4a52eed1
noncomputable def c120tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x12a382002fa4a529575016fa4a529575002fa02529575016fa00009575002fa00129575016fa00129575016fa02529575
noncomputable def c120tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 22721959261) c120tlrl c120tlrr
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25262997647057) c120tll c120tlr
noncomputable def c120trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5f5d001294ba05f5d000094ba2df5d000094ba000050012a91e000050000048a2df5d0000048a000004ab2a616000054ab2a91e
noncomputable def c120trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x174a559d460001702559d46000b702559d462df5d4a5294ba05f5d025294ba2df5d025294ba05f5d4a5294ba000b700009d46
noncomputable def c120trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 808540479591610) c120trll c120trlr
noncomputable def c120trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xc025598ab016fa00000a27000b2000098ab000174a52acea000b70012acea000170252acea000b70252acea000b74a52acea
noncomputable def c120trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x16fa4a52aa67016fa0252aa67002fa4a52aa67016fa0012aa670000c4a5598ab000b24a5598ab002fa0012aa67002fa0252aa67
noncomputable def c120trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 764543342763) c120trrl c120trrr
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 787226139974) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1253221250) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x4a559025594ab2a4a52a0252a0012a4a52902529001290000900000), (unpackWindows 6 4 5 0x16fa002fa000b7000170000500000), c120t⟩
theorem c120tlll_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tlll.values = true := by
  decide +kernel
theorem c120tllr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tllr.values = true := by
  decide +kernel
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 104815628818216) c120tlll c120tllr (by decide +kernel) c120tlll_closed c120tllr_closed
theorem c120tlrl_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tlrl.values = true := by
  decide +kernel
theorem c120tlrr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tlrr.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 22721959261) c120tlrl c120tlrr (by decide +kernel) c120tlrl_closed c120tlrr_closed
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25262997647057) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trll_closed : every (GhostNGram.checkLocal c120M c120S 3) c120trll.values = true := by
  decide +kernel
theorem c120trlr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120trlr.values = true := by
  decide +kernel
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 3) c120trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 808540479591610) c120trll c120trlr (by decide +kernel) c120trll_closed c120trlr_closed
theorem c120trrl_closed : every (GhostNGram.checkLocal c120M c120S 3) c120trrl.values = true := by
  decide +kernel
theorem c120trrr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120trrr.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 764543342763) c120trrl c120trrr (by decide +kernel) c120trrl_closed c120trrr_closed
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 3) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 787226139974) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 3) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1253221250) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 15183589207
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf133000310000c003c03031
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc03430d3fc7ff1003730d
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c121tll c121tlr
noncomputable def c121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bf32303bc0e0ccb332c0c8c32f0c8f32
noncomputable def c121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0f3c3cf03ff33b0333c3bf0e333b333
noncomputable def c121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c121trl c121trr
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121trl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121trl.values = true := by
  decide +kernel
theorem c121trr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121trr.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c121trl c121trr (by decide +kernel) c121trl_closed c121trr_closed
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1167589207
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e3fc8c0ec0ccf3230c8332033400000c40f10f34cf2
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 8911589207
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c320cc80f1000030000c40cd
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f33c3b033cccccf3
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 21711589207
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc83cd30c83320cc40f100003c000c40cd
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf3cfccff3c0cf3333fc8c0e3c3b0f3
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 85989287
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c43c00000300030000c
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033038f0e000ccf230c83323cc8ff2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 725989287
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c40f10034cc00000c003c0000c
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0e00ccf3200c8c320cc8c0e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 789989387
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cd3334fcd30c4f31000000c00c40f1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303830e3c3bcf20cc8f32fccbff2
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 85989487
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd30c4f3103c73c000f33000003000c300031
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cf03303830e3c3bf32f3c833230cbc323ccbff2
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 725989487
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d00c40f13037cc00003c00fc0003c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccf0e30cc00e30c83323cc8c0e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 5215589207
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f103343c000003000300031
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c380030c0cff20cc8f3233c8c0e
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 5855589207
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c400d0c34cc00000c003c00031
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330cccc0e30c83323cc8f0e
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 15775589207
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccd3f34c323cc40f1000003130c40cd
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c38f0e000fff23ccbf32f3c8c0e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 16415589207
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f34c320334ccd0f343313cc403100000c030c40f1
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f303830e3c3bcf23fcbf320cc8f3233cbff2
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 18015589207
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f340f130c4f3103370c0cf003000003000cc00031
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0300fc0030c38f0e300fcf2ffc8f32f0c8332fcc8c0e
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 18655589207
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403103c400d3c03f000000c00f003cc0
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3300fcf0e00ccc333cc800e00c8c320cc8c0e
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 37989207
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf30003103c4f000000c00f003f00
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3cc803e30f8c323c340cd00c8332
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 111589227
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3330cc0c3000cc03330c0f000c0c3003000003000cc033c0
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c40cdc3c7f3103c4cf1ccc7c310cc7031cf3003130c4f31
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf23cc8332cccbf3230c8fcdff343cd3337ccdcf37c32
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0ccc3f00ff03f30f33e3cfbc3effc8c3e0cfbf3e
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 111589247
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x337ccf13f3c7fcf1c00c40cf100003c00c000c70cf1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3cccfbf33e3c30fc3320c0c80332c0cc8333e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 111589267
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cdf03c40cf100334003100003c000f0030f031
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30f333e3c00f303e0c0cbf03200cc8333e
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 111589287
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x337ccf13f3c7fcf1c00c40cf100003c00c000c70cf1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30ff33ec000cf0c3f0cc8333e0c0c80332c0ccb333e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 111589327
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc330ccc3033c0c0333003c00c000003000f003f00
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333400d3037c0d3cc7f3100c4c31f0c40f1
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3efccbcf2ffcbc320cc80323f37fcd30c8f32
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc3300fc030cf8f3efcf8f03
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 111589347
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3330c00003000cc033c0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337f3130c7c313cc40f1
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffc8332ff34c32f0c8f32
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff033cfbf3ef00ccc3
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 111589367
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3330c00003000cc033c0
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337f3130c7c313cc40f1
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffc8332ff34c32f0c8f32
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff033cfbf3ef00ccc3
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 111589387
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3330c00003000cc033c0
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337f3130c7c313cc40f1
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c144tll c144tlr
noncomputable def c144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ef3cbff230f8f3230cbc320ccbf32
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0cf03fcf8c03f00ff03
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trl.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 111589427
noncomputable def c145tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc03c03f00c303c0000030003003300
noncomputable def c145tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3c3cccf303ccf00fc0ff00c3c
noncomputable def c145tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15552) c145tlll c145tllr
noncomputable def c145tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fff0031c0c73fcc3f0cfcf3f0ffc
noncomputable def c145tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc037cf100370f13cc7f3103c4cf1
noncomputable def c145tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c145tlrl c145tlrr
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c145tll c145tlr
noncomputable def c145trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3334f0df03430dcc37f0d
noncomputable def c145trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8c32ff34032c0cbc32
noncomputable def c145trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c145trll c145trlr
noncomputable def c145trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef0f833eccfb03ef3cbff200f8c3e
noncomputable def c145trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff03300fc033c0ccc3
noncomputable def c145trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c145trrl c145trrr
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tlll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlll.values = true := by
  decide +kernel
theorem c145tllr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tllr.values = true := by
  decide +kernel
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15552) c145tlll c145tllr (by decide +kernel) c145tlll_closed c145tllr_closed
theorem c145tlrl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlrl.values = true := by
  decide +kernel
theorem c145tlrr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlrr.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c145tlrl c145tlrr (by decide +kernel) c145tlrl_closed c145tlrr_closed
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trll.values = true := by
  decide +kernel
theorem c145trlr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trlr.values = true := by
  decide +kernel
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c145trll c145trlr (by decide +kernel) c145trll_closed c145trlr_closed
theorem c145trrl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trrl.values = true := by
  decide +kernel
theorem c145trrr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trrr.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c145trrl c145trrr (by decide +kernel) c145trrl_closed c145trrr_closed
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 111589447
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd033c400cd0c334003100000c03cf00f33031
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c30ccf830c3cc30cc33e3c0c8033200cfbc33e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 111589467
noncomputable def c147tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25872810001bc1ca040f9462aaec2de518aabb000000022812de403aabb00f91e2aaec00000000400b790000aa403e403aabb0b791e2aaec
noncomputable def c147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c55bc5dbcaa0000e080f946315552de518c55540029d5bc5d2de403c55540f91e315550001156f0f4b79000755503e403c5554b791e31555
noncomputable def c147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38421) c147tll c147tlr
noncomputable def c147trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f2a9e318aabcaa78c62aaf2a80078aa7caa03c62aaf2a80f18aa000a04b2e78002ab78b9e0000ade0e08002800048a0000ade1e59f2a80078aa
noncomputable def c147trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7c55b963016f156e58c05b8009933001e756e58c05b9d5b963016e78ab728007c62adcabcab18c62a805b80eadca001e78ab72805bc62adca
noncomputable def c147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2141785888938) c147trl c147trr
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1229698) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x455b3ab6ade23189e3101e204b23151e2a01d400240038000), (unpackWindows 6 3 5 0x5b96f203e4003c0028000), c147t⟩
theorem c147tll_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tll.values = true := by
  decide +kernel
theorem c147tlr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tlr.values = true := by
  decide +kernel
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38421) c147tll c147tlr (by decide +kernel) c147tll_closed c147tlr_closed
theorem c147trl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trl.values = true := by
  decide +kernel
theorem c147trr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trr.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2141785888938) c147trl c147trr (by decide +kernel) c147trl_closed c147trr_closed
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1229698) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 111589487
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc3373031033c400cdf00f0003100000c000300f03031
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30f30030c30f30c330cfbc33e3c0c8033200cf8333e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 111589527
noncomputable def c149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf30fc3f03fc0c0f0cc0f3033000003000c3033c0
noncomputable def c149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333430d3c37f0d3cc7f3100c4c31f0c40f1
noncomputable def c149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c149tll c149tlr
noncomputable def c149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3efccbcf2ffcbc320cc80323f37fcd30c8f32
noncomputable def c149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc3300fc030cf8f3efcf8f03
noncomputable def c149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c149trl c149trr
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c149t⟩
theorem c149tll_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tll.values = true := by
  decide +kernel
theorem c149tlr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tlr.values = true := by
  decide +kernel
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c149tll c149tlr (by decide +kernel) c149tll_closed c149tlr_closed
theorem c149trl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149trl.values = true := by
  decide +kernel
theorem c149trr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149trr.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c149trl c149trr (by decide +kernel) c149trl_closed c149trr_closed
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 111589547
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd3c334f0f1fc3c40cf1000c4f03100003c000f00f3f031
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30ff33efc00cf0c3fc0f8333e0c0cbf03200cc8f33e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 111589567
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc733cc3f33fcc3033c00003000cc0303c
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f340f1f0c4f31fcc40cd
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3230cbc320ccbf32
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0fc030cf8f3efcfbf03
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 111589587
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc0f333cc3f30c00003000cc033c0
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337f3130c7c313cc40f1
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffc8332ff34c32f0c8f32
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff033cfbf3ef00ccc3
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 175589207
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30cf0c300cf8f03200cc8333e0c337c00d003340cf1000000031300343032
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 239589207
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032fc3c40cf10033730f10000000310c3c4f0f1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c30ccfb3003fc00cf03e0c0c80332f00fbf03e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1583589207
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x4a559b3500000566c728100000000095150000000002281036144a5297282ce144a5297280000002547281036140252972803614001297282ce1400129728036140000972800000000001002ce14000001002ce14000097282ce1402529728
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x16704a52956d016700252956d001b04a52956d016700012956d016700000956d001b00012956d001b00252956d001b04a52edd1001b00252edd1016700252edd1001b00012edd1000054a559b4d0167000002dd1016700012edd1016704a52edd1
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21514001229) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xb30012acc20361b4a5294ba2ce1b4a5294ba0361b025294ba0361b001294ba2ce1b001294ba2ce1b025294ba0361b000094ba000050012a99e000054ab3699e2ce1b0000048a000004ab36382000050000048a000004ab366962ce1b000094ba
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x16704a52aa67016700252aa67001b04a52aa67016700012aa67000b34a55985b001b00012aa67001b00252aa67000b30255985b000b30000982b0000d0255985b000b34a52acc2000b30252acc20000d4a52acc20167000000a270000d4a55985b
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55873547458) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1221506) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x4a559025594ab364a52a0252a0012a4a52902529001290000900000), (unpackWindows 6 4 5 0xb301670001b00000d0000500000), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 3) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 3) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 3) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21514001229) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 3) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 3) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 3) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55873547458) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 3) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1221506) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 7983589207
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf100370f1f0c40f133c4031c0c4c000003000f000c31
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8ccdf3340cd3037c0dc334032
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033cfbf3e000fc3e0cfb03efcc803e30fb33e
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30ff30c00fc03c0c3c30cf030c0f303fc0ccc3
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14383589207
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100340f1c3c4cf133000310000c003c03031
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8032c0c8c32c334ccd0c3730d0337ccd
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00cf3efcf8003f0f833e3ccbf3230fb33e
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33fc30ccc3cc0ff03030fcc3
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part063
