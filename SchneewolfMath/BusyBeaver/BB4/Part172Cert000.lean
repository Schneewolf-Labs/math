import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c0M : Machine 4 := unpackMachine4 8279061217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c00d00c003103c4c02
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 21079061217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300fccce3008c0ec00c3f1003403100c00f003c430d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1047061217
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd3008c0e03c400d00c0cf000c40cd
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 8919061217
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc23c08cc2033400d0c34c0203c40310cc433000c0c303cc03f1
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfcc3cff3c03f0cf33cf333c3ccfce3c38ccec0cf3f3
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 21719061217
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3ff3f38c0e333b0330c343f1003403100c03f003c4c02
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 791381597
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c403100c003cc0f3031
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333ccc0e3037c0d30080f3
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 408661537
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bc03303830d30c8cce0fc403103c4c3c00c03f003f000d
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1048661337
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xd0c0c80c310ff300031003c430cc0f330030c000c00c3003c3033cc
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccfff33fcccf0f33f3ccf0333f0cc300e0ccc83f320f038f333
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1048661357
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c34c3230380f100c0ccc00c400d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1048661377
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032030c400f1000343fcc000c030cc0cf300031
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccf0f33cfcc0f0e0fcc8300e00c38f033
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1048661537
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bc33303830d30c8cce0fc403103c4cfc00c03f00ff000d
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1048661557
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3cd30c8c0e03c400d00c0cfc00c40cd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1176661217
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8c0e333800d00c003103c430d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 792981397
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf100c703100c00ccc3300f1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0e3037c0d30cbc0e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 792981597
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0ef334c320fcf00dc3c400d00c403003f30fc03c4ccd
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2327069217
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0308c0e333800d0c340f100c00f00fc4002
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 15127069217
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc70f000c0c3003c0cf0
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c34ff1c3c43f1cfc400d
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc230080c2c30b3cd03370cd0f34002
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300ffcce30380ce3338033
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 408669597
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3300cc0e3c38f0300c80f1003403c00c03300cf0332
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 1048669337
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330ccc0e3c38f3300c80f100340cc00c03300f30332
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 2456669217
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dc3c4cf1f3c4f31fcc433100c3030ccc40f1
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f03fc0e033b0ce33cbcf2f034032c0c8c0e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 15256669217
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c3100c3c3030c4331
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc3430dc3c400dc03730d
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c20tll c20tlr
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ffccec338cce30ccc0ef3cb00ec3c8032f0c80f233c80ce
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 8920669217
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff330380320cc80f100c03300034f0e
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 151397537
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cc0e0c34c0233380f10fc403c00c00f000c400d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 151397577
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0e000ccc23c080c2303800d0cc40f10cf00300cc003c00c4c02
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 20632197217
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd0fc400d0c343f000c40f000c3c3033c00f1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c300ff03f3f3800330c8c0e33380c3
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 152997337
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c0c300e0303430320cc3800f1033c400cc000c00330000c4000d
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 152997377
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c00030030c30ce00cc8300e0f338030d00fc4000d000c40030033c000cc003c43032
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 152997397
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c8c0e000c0f100c00cc00c400d
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 152997557
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c330c8c0e33383f1003403100c00fc03c430d
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 216997257
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33338003003803230c8c0e00340f10fc40cc00c00f000c430d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 216997457
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700dcfc70f10fc4ff1c0c70fc00c70f000c00f003f00f1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30c003333bccec00cc320038f0d0c3730d00c8c0e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 23767397217
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f100340cd3cc0cf000c0c300cc0ff0
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0330f08c0e3c38333
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 791397337
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330037c023038c3100c000c30300f1
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 791397377
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e00cfc020008c020038c3103c4c0c00c000c00c400d
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 791397577
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc7333c0c0c73031cc0f0033c000c003300c0f0333c
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0373cf100034300dcc3c40cf1cccc400f10c3c43cf1
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0383cc23f308300e0c308f0c20f0373c0d3c0080cc2
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc333000ccc03300ccc0cce3cc3800ce30338ccce
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 21272197217
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4ff0ffc0c31f3c03f000c3c3033c33f0
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3430dcc34f0d003700dcfc4ff1ffc4c0d
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff38c0e333bcce3f37fcdf3343cdcf37c32
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcf3f3c0cc0f3c3cf03f
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 792997337
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f31003c43c310ff3030310ccc430cc0f330030c000c00c3003c3033cc
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c333ffc8300e0f038f0f23f3c8f3323c0c8fc323fcc8f3f2
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 792997357
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cf033f0c830dcc34c0ec0370f10034c3100c0ccc03c4c0d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 792997377
noncomputable def c38tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c43ccccf33330cc000c00cf00c3300ccc
noncomputable def c38tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc034000d0c03400f1030c43c31cf0c403f1
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c38tll c38tlr
noncomputable def c38trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc38f3320c03803320cc37330d3c0c83332
noncomputable def c38trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033ccc0330c3383cce000cc00f3
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c38t⟩
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tll.values = true := by
  decide +kernel
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlr.values = true := by
  decide +kernel
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trl.values = true := by
  decide +kernel
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trr.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 793317217
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cf033303b30df0c8cce303400dc0340f100c0c31c3c430d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 21336197217
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400d0c34ccd0fc00f100c3c3033c03f1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcf03f03fc0333038cce3f380f3
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1174597497
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37f3103c70f10cc733100c003cc0f0f31
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33033b0ce00cfcc2030b0c23308c0e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1176197577
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd0c37ffc0cc40f133f3cfc00c0c3cf0f0ffc
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3ce3f3803330380ce33c83f23fc8cce
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1687101217
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c40f000c70310cc0f3000c0c30f0c3f30
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30373f1003700d03c70f1ccc4f31fcc43f1
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c023c08ccdf334c02fc340cd0c3730d3c370cd
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f303c30f00f3c38cce330bcc2303b003
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 14487101217
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x34f331fccc400f1000c40331000c03030cc0c03331
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc300e3000cc03f0c308f0c230337c0cd0c00bf0c2
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 8279101217
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c00d00c003103c4c02
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 14679101217
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xd00334f331fccc400f1000c40331000c03030cc0c03331
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcc0030c00c003f3c30bf0c2f033430020c308300e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 21079101217
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02003430d30080f100c00f000c43f1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03c30cc033c38ccec00f303
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 2007101217
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03ccc2f308c0ec334c02003700d0337c02
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 3287101217
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03ccc2f308c0ec334c02003700d0337c02
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 4567101217
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c403100c0c30c0c4331
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff308c0e00ccc02f00b0cdc0340cd0008cc2
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 5847101217
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c403100c0c30c0c4331
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03fcc23038033300bc02c0340cdc334cc2
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 9687101217
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03ccc2f308c0ec334c02003700d0337c02
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 10967101217
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03ccc2f308c0ec334c02003700d0337c02
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 12247101217
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c333f0fc3c3ff30cc3c33cf0fccc3fc30cccc3f030000c33030cf0c33f30
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd333343f0d03034330d303343f31003c40031cffc3fff00ccc4000d
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ccf0330c038f3c23ff083c0e3c30830020f008cfcd30f34f3cd3ff34fcc2
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc0cff0c3fcf0ff333cff33f003cf3333f0ccc33333ccfcc0f
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 14807101217
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fccc2f308c0ec334c02003700d0337c02
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 16087101217
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fccc2f308c0ec334c02003700d0337c02
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 17367101217
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fccc2f308c0ec334c02003700d0337c02
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 22487101217
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c4f31fcc70f10cc4c31f0c403100c0c30c0c7331
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc0e330bcc2f03b0cd300bc0dc034c0d0337c02
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 23767101217
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fccc2f308c0ec334c02003700d0337c02
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 15255101217
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c0c3000c7c31
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fccc2f308c0ec334c02003700d0337c02
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 8919101217
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e3008f0203c40300cc00310034f0e
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 21719101217
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303830d3008f0203c43f100c03f000c400d
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33cf3f33fcf3333338fcec0cf0f3
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 727421297
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c4331cc30c0c0c3000c00c0c30c030f0c
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300cfcc2303b033f00b0cd300b00dc3c400d0334cc2
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 727421497
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00f003103c7cf000c3c30fcc3ff0
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccf0e30ccf023334fcd3008c0e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 18647901217
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c40f10037cf000c3c30fcc3ff0
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc333cccc0e3f34c023c08f0e
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 24221217
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0e3cc8c0e3f3430d3334c3203c7ff000c7f3000c3c30f3c000d
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 408701337
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030034c32303803100c000c30300f1
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 408701437
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c0e3334fcd30c8f0e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 408701537
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340f10fc400d3cf00fc00c03f030f0031
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30ccce3cc8c0e3c38fce
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 14680701217
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1003430df3c3ff000c3c30fcc0031
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffcc3ff0cc3f3c3bc0330c8f32303bf03
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 728701217
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xd030340031fcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fcccf0330c0383c0e3f0ccffcd0c0c8fccd0fc34f0cd3cf343c32
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1048701337
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc33003403103c4ccc00c030c3f30c32
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1048701357
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc330c340f10034fcc00c0ccc00c4c32
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1048701377
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38c0e0c3bc3330c80f10034fcc00c0ccc00c4f32
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1048701437
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d03c400dfff3cfc3ff0031fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc33ff37ccd3f37f0d0c34f0d3334c32
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1048701537
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340f10fc400d0ff0ffc00c03f033f0031
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccce3cc8c0e3c38fce
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1112701217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc333f3430d33340f100c00310034c32
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1176701217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f0e333bc333cc830d30c80f100c00310034c0e
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 793021397
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0cccc0d30c8c0e03c4cf100c00cc00c400d
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 14105021497
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03f003103c7cf000c3c30fcc3ff0
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0e30fcf323334fcd30c8c0e
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 5849501217
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cccf2303800f03340f1003403100c0c300cc4c32
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 18649501217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d03034330d003c7fff0000c4000dff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc00ff3fcccfc333cccc303f0f0383c320c038ffcd3f334f3cd0c0c8f033
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 727109237
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c703130c4c0c00c303030c0031
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0df03400dc3c4cf1f3c700d
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c83tll c83tlr
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cfc0ec038c0e00cff02cc08f02f008002c008c020c0800e
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 727109257
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cdc0c40f100c0c3030330f1
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c08c0e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 727109277
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb00d03370cd03c70f100c0c30303000d
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 727109297
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb00d03370cd03c70f100c0c30303000d
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 727109377
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334002c0370f100340cdf0c703130c4c0c00c0c3000c40f1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033c038c0ec0ccf02fc08302300bc02cc0800e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 727109437
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0cfcf0f3ff030f0f3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd303400dc037c0d03c4c31f0c40313ff3ffcc0c70f1
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0800ecc0bc020c08f02c00bfcd000b3cdf3343cd3f34c02
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cc333cccf0f300ccf0efc3830e303bc0ecc3b033
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 727109457
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd000800dc0340cdf0c40f100c0c3030f30f1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc0e00cf033cc08f02300bc020c0bf02
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 727109477
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b00d03370cd03c70f100c0c3030f000d
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0bf02f008302cc08c0e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 727109497
noncomputable def c91tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9e2f8bb8052601e2ee26b9e1d8bb805278762ee00698000bb0000000006026b480001809ae600016326b98078bb8
noncomputable def c91tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca066b9e2f85dc05278be17726b9e1d85dc052600017726b980785dc052601e1770149e1d85dc
noncomputable def c91tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88553262008) c91tlll c91tllr
noncomputable def c91tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1735df0ec4d5cd6ec3b136935bb0ec4d0028ec3b1369358f0ec4d5cd6000f0969358003c255cd63c3b13400a0f0ec4d
noncomputable def c91tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x28ec5f135735bb17c4da4d6ec5f1369358f17c4d00297c3b1340030017c4d5cd63c5f13400a0f17c4d
noncomputable def c91tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2831959518285) c91tlrl c91tlrr
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51221) c91tll c91tlr
noncomputable def c91trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x149e1d872e9ae601e1cb8149807872e9ae78761cb8002800060ea4d77c5f13400a5f17c4d00000640c0800002f8a1a
noncomputable def c91trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa4d6000e78c003000c9c35cd6000e78d735800048305278be1cb800061d8a5200018be294a9358000483
noncomputable def c91trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661238671150) c91trll c91trlr
noncomputable def c91trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa00179e35cd77c3a78e935df0e9e300297c3a78e935bb0e9e3a4d63c3a78c00a0f0e9e35cd6ec3a78c00a3b0e9e3
noncomputable def c91trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x297c5e78d735df179e3a4d77c5e78e935bb179e3a4d63c5e78c00a0f179e35cd6ec5e78c00a3b179e3
noncomputable def c91trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594925087203) c91trrl c91trrr
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594925050339) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595008973901) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62f8c3b001e2f8bbb171e2e005ef873b0e1e1c00300018000), (unpackWindows 7 3 5 0x50149cd73a4d6b9ac0030000), c91t⟩
theorem c91tlll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlll.values = true := by
  decide +kernel
theorem c91tllr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tllr.values = true := by
  decide +kernel
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88553262008) c91tlll c91tllr (by decide +kernel) c91tlll_closed c91tllr_closed
theorem c91tlrl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlrl.values = true := by
  decide +kernel
theorem c91tlrr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlrr.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2831959518285) c91tlrl c91tlrr (by decide +kernel) c91tlrl_closed c91tlrr_closed
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51221) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trll.values = true := by
  decide +kernel
theorem c91trlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trlr.values = true := by
  decide +kernel
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661238671150) c91trll c91trlr (by decide +kernel) c91trll_closed c91trlr_closed
theorem c91trrl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trrl.values = true := by
  decide +kernel
theorem c91trrr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trrr.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594925087203) c91trrl c91trrr (by decide +kernel) c91trrl_closed c91trrr_closed
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594925050339) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595008973901) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 728709237
noncomputable def c92tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c92tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c92tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c92tlll c92tllr
noncomputable def c92tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c73ccc333ccc0f33fcc
noncomputable def c92tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c92tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c92tlrl c92tlrr
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c92tll c92tlr
noncomputable def c92trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc3430dc034c0df03730d
noncomputable def c92trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc323ccb0323f37fcd00c8c32
noncomputable def c92trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c92trll c92trlr
noncomputable def c92trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f0efc3830ec038c0ef03b30e
noncomputable def c92trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333f3bfce30ccf33
noncomputable def c92trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c92trrl c92trrr
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tlll_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlll.values = true := by
  decide +kernel
theorem c92tllr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tllr.values = true := by
  decide +kernel
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c92tlll c92tllr (by decide +kernel) c92tlll_closed c92tllr_closed
theorem c92tlrl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlrl.values = true := by
  decide +kernel
theorem c92tlrr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlrr.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c92tlrl c92tlrr (by decide +kernel) c92tlrl_closed c92tlrr_closed
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trll_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trll.values = true := by
  decide +kernel
theorem c92trlr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trlr.values = true := by
  decide +kernel
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c92trll c92trlr (by decide +kernel) c92trll_closed c92trlr_closed
theorem c92trrl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trrl.values = true := by
  decide +kernel
theorem c92trrr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trrr.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c92trrl c92trrr (by decide +kernel) c92trrl_closed c92trrr_closed
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 728709257
noncomputable def c93tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x27baf2dccd801ebcb73362afaf2dccd8abea01f3362afaf33ccb001ea01f33627ba807ccd8abebcb732c2afa8000cb0abea01f32c27ba800050c00000000600a74800018001ea00032c2afa833ccb0
noncomputable def c93tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9eea0cf1590bbaf33c5649eebcb715927ba807c5642eebcb71590bba833c5649eea00015927baf33ccd82eea000159007af33ccd8abea0cf33627ba833ccd8abebccf3360bba807c564
noncomputable def c93tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32886738136) c93tlll c93tllr
noncomputable def c93tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdd559e5a13405de796e55dd559e321377550f8c84ddd556e321377555b9684d514e000f8977550f9681500016e5a0540006796281dd540000a04000000328100000032057755000c84d
noncomputable def c93tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdd543e5a7c77555b969f154f79e67954003e799e55dd5f9e6795775500039f1dd5f6e6795553d8f99e55000f6e679540038f99e55000e00679577578019e55dd5e3e6795553ddb99e55
noncomputable def c93tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1459726413397) c93tlrl c93tlrr
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730243638628) c93tll c93tlr
noncomputable def c93trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xbbaf1907aa2eea0641eaa7ba81907aa00000cf2c7aaa9800060eaa8a01f2c78000733cb1e0001cb40e0aaa2800038200000640e0b7555b999f1dd5400667c77550f999f1dd559e667c4002800060e
noncomputable def c93trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaaa6000199aaa9807c666000bccf3768002833cddaaaa60cf376aaa9f33cddaaaa601f3768bbaf33cb3e9eebccf2cf8bba833cb3e2eebcb41eaa7baf2d07aa9eea0cf2cfaaa9f2dcdda
noncomputable def c93trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730241886122) c93trll c93trlr
noncomputable def c93trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdd5e3e5ab0c003db96ac3dd5f9e32b0f7578f8cac3dd5f6e32b0c0038f96ac3000e0032b0eaa9f33cb6e514e000120c002f2dcb6eaaa60cf199aaa9f33c666aaa7cb72dbb757800cac3
noncomputable def c93trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1779e66bcd53de799af301776e66bcc05d8f99af354f63e66bcd53ddb99af301760066bcd53ddb96af354f79e5abcd53d8003af3000f9e5ab0f757e796ac354f63e5abcd53d8019af3
noncomputable def c93trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3803155360451) c93trrl c93trrr
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931838273126) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802496854513) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x733c0679cb7003e6799b7323e6400ce796b72c3e5b3c65b8c1f1800300018000), (unpackWindows 12 3 5 0x54f602ee7ba9775aaa7babf75528a7000f55140028000), c93t⟩
theorem c93tlll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlll.values = true := by
  decide +kernel
theorem c93tllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tllr.values = true := by
  decide +kernel
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32886738136) c93tlll c93tllr (by decide +kernel) c93tlll_closed c93tllr_closed
theorem c93tlrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrl.values = true := by
  decide +kernel
theorem c93tlrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrr.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1459726413397) c93tlrl c93tlrr (by decide +kernel) c93tlrl_closed c93tlrr_closed
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730243638628) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trll.values = true := by
  decide +kernel
theorem c93trlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trlr.values = true := by
  decide +kernel
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730241886122) c93trll c93trlr (by decide +kernel) c93trll_closed c93trlr_closed
theorem c93trrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrl.values = true := by
  decide +kernel
theorem c93trrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrr.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3803155360451) c93trrl c93trrr (by decide +kernel) c93trrl_closed c93trrr_closed
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931838273126) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802496854513) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 728709277
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33400f10003430cd030c4fc31000c0f030fc033fc31
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc3033cc0ccf0f30c038030ef00c83332fcccbc30e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 728709297
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c4000df0337f00c000c330303c0c00c31
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3f00cc30333c3cc300e0ccc8f332fccc8030e
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 728709337
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334c0df0340f1f333fcc00c400d
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038c323f37fcd00c8f32
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333c3bf0e30ccf33
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 728709357
noncomputable def c97tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333c0cfc33cf000c3c30fcc3ff0
noncomputable def c97tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc34c0d00c40f10037c0d
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c97tll c97tlr
noncomputable def c97trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038c323f37fcd00c8f32
noncomputable def c97trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333c3bf0e30ccf33
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tll.values = true := by
  decide +kernel
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tlr.values = true := by
  decide +kernel
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trl.values = true := by
  decide +kernel
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trr.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 728709377
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337c0d333400d00c40f13037cccf033f0cf3c0030f0c3f30ffc3fcc
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc33fc38c333ccc30e303bc0e3ccbfcd00c8c320038f0e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 728709437
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337c0d333400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc33fc38c333ccc30e303bc0e3ccbfcd00c8c320038f0e
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172
