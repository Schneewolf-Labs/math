import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c100M : Machine 4 := unpackMachine4 728709457
noncomputable def c100tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27ba807ccd801eb07733627ba833ccb09eebccf32c007a807ccd89eea00032c27ba807ccb000000000600a74800018001ea00032c27bac1dccb0
noncomputable def c100tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd560000a04bbac1dc5e42eea0cf1790bbaf33c5e49eebccf3360bba80005e401ea0cf33627ba833ccd801ebccf3360bba807c5e4
noncomputable def c100tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730191867096) c100tlll c100tllr
noncomputable def c100tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3755e79684d0176c83b9577558f8c84ddd56ee32137755e78c84d0000ee5a0556538003e2500019e58a04000000c815dd563e5a057755800c84d
noncomputable def c100tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd56c83a7c4003e799e555cf79e6795775580039f15cf63e67954003bb99e55000e006795573d8019e55000e3e6795573dbb99e55
noncomputable def c100tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25193147989) c100tlrl c100tlrr
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c100tll c100tlr
noncomputable def c100trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ab2807cb1e00000cf2c7800072d0382000a000183aab9800060edd579e667c6ab28000382dd5600667c77558f999f1dd56ee667c40000190382
noncomputable def c100trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaae601f1998002833cdda000bccf376aab98000666aae606436eaab9f190dba2eea0641cb8bbaf19072e2eebcb41cbaab9f2d0dba
noncomputable def c100trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120834846) c100trll c100trlr
noncomputable def c100trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cf6ee32b0c003800cac35cf60032b0d73d8f8cac3aae60cf2dbaab9f33cb6eaae60cf199aab9f33c666000b0772db96538000483
noncomputable def c100trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1779e66bcc05d8019af301763e66bcc05dbb99af35cf6ee5ab0c003e796ac3000e3e5ab0d73d8f96ac3000eee5ab0d73de796ac3
noncomputable def c100trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1597165324995) c100trrl c100trrr
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936081860198) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802616883697) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x399e033c83b801f33ccbb991f3200673cb3b961f2dcb438c80190b41cc83b3c63b8c1f1800300018000), (unpackWindows 10 3 5 0x173d80bb2eeb55cf755aca7000f55940028000), c100t⟩
theorem c100tlll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlll.values = true := by
  decide +kernel
theorem c100tllr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tllr.values = true := by
  decide +kernel
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730191867096) c100tlll c100tllr (by decide +kernel) c100tlll_closed c100tllr_closed
theorem c100tlrl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlrl.values = true := by
  decide +kernel
theorem c100tlrr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlrr.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25193147989) c100tlrl c100tlrr (by decide +kernel) c100tlrl_closed c100tlrr_closed
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trll.values = true := by
  decide +kernel
theorem c100trlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trlr.values = true := by
  decide +kernel
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120834846) c100trll c100trlr (by decide +kernel) c100trll_closed c100trlr_closed
theorem c100trrl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trrl.values = true := by
  decide +kernel
theorem c100trrr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trrr.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1597165324995) c100trrl c100trrr (by decide +kernel) c100trrl_closed c100trrr_closed
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936081860198) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802616883697) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 728709497
noncomputable def c101tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ae600017726b982fabb89ae7abeaee0079e9dabd001e60002ec26b9807abb8000000006026b480001809ae600016326b9e9dabb8
noncomputable def c101tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812e660be97726b9eafa5dc2e67abe9770b99e9da5dc9ae601e9770b99807a5dc9ae7a7697726b982fa5dc
noncomputable def c101tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797119088092) c101tlll c101tllr
noncomputable def c101tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3335bb4ed4dccd63d3b53405c8f4ed4d5cd6ed3b5373358003d25000000320540003b548155cd6000f4957358f4ed4d
noncomputable def c101tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3335bb57d4dccd63d5f534003bb57d4d5cd6ed5f5340038017d4d5cd77d3b537335df4ed4d01737d3b5357358f57d4d
noncomputable def c101tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24892468557) c101tlrl c101tlrr
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99959425) c101tll c101tlr
noncomputable def c101trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9e9da72e0001abea87a6b9807a72e2e6601e9cb8002800060eccd77d5f53400001903820001aa40e0800002faa1e
noncomputable def c101trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bb549c35cd6000120f3358000483000e003270c002eafacd29ae7abe9cb8b99eafa72e000a0beb348002e9daa66
noncomputable def c101trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797230081838) c101trll c101trlr
noncomputable def c101trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x333580179eb5cd77d3a7af335df4e9eb5cd6005e7ad735bb4e9ebccd6000e7ad7358f4e9ebccd63d3a7af335bb4e9eb
noncomputable def c101trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5cdf579eb0172ed5e7ad735df579ebccd77d5e7ad735bb579eb5cd63d5e7af3358f579eb01723d5e7af335bb579eb
noncomputable def c101trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24830376427) c101trrl c101trrr
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909276651) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595009236301) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1abe817d69da00f57d5ddab8f57002eed52fa73b4e1e9c00300018000), (unpackWindows 8 3 5 0x1725cce6b9e66b5cd6001c0028000), c101t⟩
theorem c101tlll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlll.values = true := by
  decide +kernel
theorem c101tllr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tllr.values = true := by
  decide +kernel
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797119088092) c101tlll c101tllr (by decide +kernel) c101tlll_closed c101tllr_closed
theorem c101tlrl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlrl.values = true := by
  decide +kernel
theorem c101tlrr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlrr.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24892468557) c101tlrl c101tlrr (by decide +kernel) c101tlrl_closed c101tlrr_closed
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99959425) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trll.values = true := by
  decide +kernel
theorem c101trlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trlr.values = true := by
  decide +kernel
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797230081838) c101trll c101trlr (by decide +kernel) c101trll_closed c101trlr_closed
theorem c101trrl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trrl.values = true := by
  decide +kernel
theorem c101trrr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trrr.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24830376427) c101trrl c101trrr (by decide +kernel) c101trrl_closed c101trrr_closed
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909276651) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595009236301) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 728709537
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df0340f13ff3ffc00c43f1
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0e00c8c32f334fcdff34f32
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33fc38cce3f3bc33
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 728709557
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337c0d333400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc33fc38c333ccc30e303bc0e3ccbfcd00c8c320038f0e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 728709577
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc34ccdf33430d0034c0df034f0d
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800e00c8c323cc8c0e
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33f338fceff3bc33
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1048709437
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c400d3037ffc33f3cfc3ff0031
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3cc800e3038032f334fcdff34c32
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333c3bf0e30ccf33
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 2456709217
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ccf00ffc03830f20c03800ce3c034f0f1000340331000c3c030003c40032
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 15256709217
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccd03034f0cd003c7fff000cc4000dff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fcf33f0f0cc00ce0c0ccf03f0cc38300e0f03830f23ff3400320f3c83f0e
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 89509437
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c3803203343cd0cc80f100f033c33c003030c0f303fc000d
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 14361509217
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcc0e00c83323c380cd03c400d33c003030c0f303fc03cd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 729509497
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x340c0d0f0f3fff00c0f000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003ccfc330fc38f0333cccc300e0f038ffcd3f334f3cd000c8330e
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 7830637217
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f3008c0ef038cf1003403100c303003c4c0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 14230637217
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f000c30330380cd300bc0e00340f133c4c3000c303000c4c0d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 21910637217
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f3008c0ef038cf1003403100c303003c4c0d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 24470637217
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300ffc0e3008c0e000ccf1003403100c303003c4c0d
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 2712237217
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc32303800303c400d00c3c3000c4ccd
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 5272237217
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30c3cc32303800303c400d00c3c3000c4ccd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 7832237217
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc31003c4fff03f3c0f3f0000c4f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c3c0e0fcc8300e0000c30320f0c833cd0c3343ccd0ff343332
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 9112237217
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd000c40c31003c4f3f0000c0f0303c3c0fff0
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0c038000300c3c33320cf343fcd0c0c83f32
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 10392237217
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c03f303fcc03330000c0f0303f0c0f330
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30340cf1000340c313cfc0fff0000c400f1
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc80c320f0c83fcd033343ccd0cf343032
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030300c3c3f0e0c0383c0e0cc380003
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 15512237217
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccdf3c400d3037c3103c403100c3c3030c4cf1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff03800330cbc32303803f
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18072237217
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f1003703100c3c3000c40f1
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cff00330c8c0e000cc03
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 21912237217
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0d033c4000d030c4fff0000c400f13f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f0fc383c0e0cc3800030fcc83c320ccc83fcd0f33433cd0c0c8300e
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 216237277
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cd03c70f100c0c30303000d
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c00303cb0f2303b003
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 216237297
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cd03c70f100c0c30303000d
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c00303cb0f2303b003
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 216237497
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb00d03370cd03c70f100c0c3030f000d
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c00cc03c3c8c0e000fc03
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 216237577
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3433103c4ffc33f3cfcfff0f3c30f3c3c33c003030c0f303fc3f3c
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfce000ccce3c380ce0f38ff233c83f20cc80cd0f3403203c8c0e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 8150637217
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f3008c0ef038cf1003403100c303003c4c0d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 14550637217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d03c4cf13fc4f30c3c0c3000c3030ccc0031
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30300fff0ef338003303bc0e0334c023c08f0e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 20950637217
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d33c43f13fc70f000c733000c303003c00f1
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fff0e333bcce303bc0e3c34c023c08f0e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 22230637217
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f3008c0ef038cf1003403100c303003c4c0d
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1752237217
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10037ff000c40f103c3cf000c3c30fcc03f0
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccce3f380033cc8c0e3334fcd30c8f0e
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 3032237217
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc32303800303c400d00c3c3000c4ccd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 8152237217
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0e000cf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 9432237217
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0e000cf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 10712237217
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0e000c30330c8f323334fcd00c8c0e
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 11992237217
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0e000cf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 14552237217
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ff000c40f133c3cf000c3c30fcc0ff0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c380030c0cf320f34fcd30c8c0e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 15832237217
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccdf3c400d3037c3103c403100c3c3030c4cf1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff03800330cbc32303803f
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 18392237217
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c40f10037cf000c3c30fcc3ff0
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f000ccc33f0cc0e3f34c323cc8f0e
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 20952237217
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c43f103c3cf000c3c30fcc3ff0
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccce3f380033cc8c0e3334fcd30c8f0e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 22232237217
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0e000cf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 8152717217
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000fc030034c0d00c003103c4c32
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 14552717217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0034c0d3c3403100c0c303cc00f1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0ff03f30c0033cc8c0e3c3bc03
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 20952717217
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0034c0d0c340f100c00f000c43f1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00ff03f30ccce3cc8c0e3c38003
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 536717217
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c00e3038003003403200c003103c4c32
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 14870637217
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c03cf0f03c033303ccc030f03f0c3cc300f0c03030000c3c0303c0c3c330
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f034330d3c034000d0c0343c0d0cfc43cf13f3c430f10f0c400f13c3c4f3f1
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03bfc0efc038300e3c0383c0e3f00803cd3c0080ccd0033430cd0f334f302
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f00cfc303f03ccc003f030fffcce000cff0cefcc38f0ce3f3380333
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 22550637217
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d3c3c4000d0c03400f1000c3c0300c0c430f1
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc0333000fff00e3c008300e3c0380033
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 791437337
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330037c023038c3100c000c30300f1
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 791437357
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0230380f100c0c0c30c400d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 791437377
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e00cfc020008c020038c3103c4c0c00c000c00c400d
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 791437537
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3103c43f13cf00fc00c03f030f0c31
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c38cce3f3bfc2f00bf02f308c0e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 791437577
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c43313cc433c00c033030f0f3c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038f0e0338cc2f00bf02030bcc2
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 8471597217
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0e00cc00d00c0c3103c4c0d
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 21271597217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0fc400d3034f3100c00f030c40f1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccce00ccc0ef00bf02f308f0e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 791757217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f008c0e03c403030c400d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 2072237217
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf0ff3c3ff30303c3f0f000cc3f330000c3f030ff0c00f30
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x340cf10cfc43ff10c0c43c31fcfc0cff0fffc000f1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff320c038f0323f0c8f3323f334f3cd0cc343f0d3c334ffcd
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c00330303c330f3f338f3ce0cc383f0e3c338ffce
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 3352237217
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33400dc034ccdf0c40f100c3c3030c70f1
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc333038033c0cfc33
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 5912237217
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c32c034c0d33340f1c3c4c3100c3c30f0c400d
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc03c30fcc3c0f3c3ccc3300cf033f0cc00f
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 9752237217
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1000343031fcfc3fff00f0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c3c0e3fcc8300e000ccf0323f0c8f3cd3c334fccd3ff34f332
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11032237217
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc3f3300ccc0f3300fcc03c303f0c0f030000c03030fc0c3fc30
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d00334000d0c3c43cf10c03430310f0c7fff0ff3c3f3f0000c400f1
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc323ccc80c320c0c8f0320f0c8f3cd3ff343ccd3c3340ccd3f3340032
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c000f000cc033300c3cfc0e3cc380c0e0c038f00e0f038ff0e
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 12312237217
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1000343031fcfc3fff00f0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c00330c0383c0e0303cfc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14872237217
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f0ff3c033f0fc3c3ff303c3c0fcf0fccc3fc300ccc3f030000c030300f0c03f30
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d0f034330d0003433f10ffc4300d0c3c43c31003c7fff00ffc0fff00c0c43cf1
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e0c038f00e3ccc8f0323f0c8ff320ff34f3cd03f34fccd3c3340ccd0cf34ffcd
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f030fc0f33000fc333f000ccf3ce3ff38f0ce3cc38ff0e3f3380333
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 16152237217
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337cf10034c0df0c40f100c3c3030c4cf1
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f00cc03ff0c8c0ef038c3f
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 18712237217
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccdf0c40f100c3c3030c400d
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcf300cfc3333ccc3f
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 22552237217
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334300d0f0343cf10f0c400f10c3c4000d
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e3ccc8ff320c038f0323f334f3cd3ff34fc32
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc003f0ccfc00333f038f30e3fc380333
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 25112237217
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0cc343f0d0c334300d0f0c400f1000343c0d
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e3ccc8ff320c038f0323f334f3cd3ff34fc32
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cfc333f0fcfc003f003cc0cf300fcc0c3f
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 793037237
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330ccc0ec037c3200cf0f1f0c40f1f330030c030ccc30c400d
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 793037337
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0ef3cbc32fccbff203c4c313cc4ccc00c030c3f3000d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 793037357
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0ef3cbc32fccbff20034f3103c4fcc00c0ccc30c430d
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 793037377
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3430d3cc40f10fc4fcc00c40cc00c00f03330c31
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380330c38f0e333bcf2ffc8f32f0c8332fcc8c0e
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 793037537
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3103c43f10ff0ffc00c03f033f0c31
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c38cce3f3bff2f0cbf32f3c8c0e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 793037577
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3430d3cc40f10fc4ffc30c4cfc00c03f00ff0331
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380333c38cce0f38ff2ffcbcf2fcc8cf20fc8c0e
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 8473197217
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c38033ffcbf32f3c8c0e3f3400d3334f3100c0c3103c7c32
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 21273197217
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3400d0c34ccd3cc40f100c00f030c43f1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00ccc0efccbcf2ffc8f0e
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 793357217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333338fce303bcf2ffc8f0ef0c800d0c34f3100c0c3103c7f32
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 8534637217
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc02303bc0e33c400d00c303003c4c0d
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 21334637217
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd3034cf10fc4ff103c30f000c3030ccc00f1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fff0e333bcce303bc0e3c34c023c08f0e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 22614637217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc02303bc0e33c400d00c303003c4c0d
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 25174637217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f303bc0e00cc00d30340f100c303033c4c02
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 2136237217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ff003c43f103c3cf000c3c30fcc03f0
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccce3f380333cc8c0e3334fcd30c8f0e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 3416237217
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30c8c0e00cc00d00c3c3003c4ccd
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 5976237217
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e00cc0f30034ccd00c3c3003c4c32
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 8536237217
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c380333cc8fcd30c8c0e0037ff003c7f3000c3c30f3c0ccd
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 9816237217
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0e00ccf323f34c32303800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 12376237217
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c380333cc8fcd30c8c0e0037ff003c7f3000c3c30f3c0ccd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 16216237217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337cf10034c0df0c40f100c3c3030c4cf1
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff03803330cbc32303803f
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 18776237217
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323038ccdf334c320034c0d00c3c3003c7c0d
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f33cfcf300ccc33f0cc03f
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 21336237217
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340f10fc400d03c3cf000c3c30fcc3ff0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00ccc0e3f34c323cc8f0e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 22616237217
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c380333cc8fcd30c8c0e0037ff003c7f3000c3c30f3c0ccd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 25176237217
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc03303ccc0e30c8f323c38ccd03c400df3c0030f0c3f30ffc0fcd
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 1174637437
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf0e00cc0c203343cd30380f100f033c33c003030c0f303fc000d
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1174637497
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x34f331fccc400f1f00f00331000c0003c300f03331
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cfc0ce000cc30330c03800ce0c308f0c2fc308c0ce
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15255117217
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33300fcf0e0308c0e00cc0cd03c400d33c003030c0f303fc03cd
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1176237277
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3afe8376f44017a01dbd13afe8076f44017a0ddbd100038192f2400000000602aa38000180efaa0001430fea8000db0
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf5540000e0805eda387f9ebfb68e1fe7d550003b1d0000000ca040005a382810000003245407f001bb55
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4117397243244) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fdf001bada2f7c000eb69fdf0003ada2f7c006eb68bdf0ed1c56000a00018380006ed1c1e01fc0032b29fdf0ed1c56
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe0dda3ec0000192483efaa01da2acbd7eed1ee22f5e3b47b89fd78ed1ee2000bbb47b89fd7eed1ee2
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686628578) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52728706) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1b06ec01d80c96ed11da200300018000), (unpackWindows 12 3 5 0x7f7c5ef807f75fd017bdf55fd797aff554001c0028000), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4117397243244) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686628578) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52728706) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1176237497
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc0333338fcef0ccc0e0c340f203c403030f0f3c0034f0e
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1176237577
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0ce3338c0e03c8cf23c3800d0cc40f13cf003030f3c3cfcf030d
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 2456717217
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f303bc0e00cc00d30340f100c303033c40f2
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 15256717217
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff003c400d33c3cf000c3c30fcc0ff0
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfcf0e3f340f23038033
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1047133257
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4c0c00c0c3033c0ccc
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0230383fdc0f40fdc3f73fd
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 1176733257
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40f1c3c403d3030ccc00c0c3033c3031
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8c0e33383fdccf40fdc3f73fd
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c201M : Machine 4 := unpackMachine4 1047133277
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf3c0c0c33330f000c0c3003c0cf0
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ff1ffc43f1f0c40f1c3c73f1
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff7f3d0cf733d3cf40fd
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcce00ccc0ec00bc02c038cce
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 471933277
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230380f100c0c30303003d
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 409533277
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c03c403d3cc0c0c00c0c300cc030c
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf0e330c3c30fcb3f2ccc80f2c3c8c0e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 217373297
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f38c0030ffc8c0f20cfc8300e003f400f1000f4300c000c0303003cc70032
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 537373297
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3b0033038cf23fc80ce03f40f100f4c0c00c0c300cc4c32
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1175453297
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c03c403d3cc0c0c00c0c300cc030c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33c3b0330f08fc2303b333
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1175773297
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f100f40fd3030f0c00c0c303cc0031
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f3303830e3308fc20038f0e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1177373297
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03333c8ff230380f100f4c0c00c0c300cc40fd
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 3798493297
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0ec0cccf303c403d00c0c3030300fd
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 16598493297
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3303b033f3cccfd00f40fdf03003030c0c0c03c7cfd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1047133377
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c403d3330fcc00c4ff03030f3000c0c3033c0f0c
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf0ec0cf3330038c0e0ff4c023c0830e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1048733377
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4fcc00c40f13030f0c00c0c303cc0ccc
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf3303830e30c8f320038f0e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1176733377
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d0cf40313330fcc03c4ff03030f3000c0c3033c0f0c
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333338fcefcccc0e0c38f320ff4c320038f0e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 15383453397
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fdf008c0e30c40f100c0c30303003d
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 15385053397
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf100f40f130c7c3133c7c0c3333c3000c0c303033ccc
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffc323038cfdf0f40fdf3f7c0e
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 23064733397
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf40fd0cc40f100f4c0c3c30f3000c0c3033c0ccc
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc0ce3338c0e03c8cf23c3803f
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1047133457
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7c3c33f3cfc33c3cf000c0c30f0c0c3c
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfffdf008c0ef3f43fdf0f40fd33f4ffd
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 10263933457
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c00fdfc008300e3c0c400f1000c030300c0f0003d
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 23063933457
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f3f0f00c0f030f0000c03030fc0c0f0f0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f4003d3c0f7f0313c3f3f0fc3c0c400f1
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff7f0fd00ff400fd0ccf4f33dfccf4f0fd
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fff0ce3c0fc30cefcff7f0020c038f0ce
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1176733457
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3df0f7c3133f3cfc03c7cf030f3c3000c0c3033c3c3c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0ccc0efff7c32333bcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 10265533457
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cfccc0303cfc0f03330000c03030fc0c0f330
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03dfc3c4003d3c0f400f1fccf0f031fc0c4f0f1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfdfc3f40cfd0f3f400fd0f0f4fc3dff0f4f0fd
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ff30e3c33c330efc0c8300efc038f30e
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 23065533457
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf4003d03cf7f031fcff0f031003c433fc0c0f3f03c3cfc000300c0c033f0fcfc0f3fc
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffcf38f0ff0cf3bf0320c038f3ce3fff40ffd0fff4f0fdffcf400fdfc3f7fffd
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1047133477
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf100f7c3c33f3cfc33c3cf000c0c30f0c0c3c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cfffdf008c0ef3f43fdf0f40fd33f4ffd
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1176733477
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433d00f7cfc03c4c3df0f3cf030f3c3000c0c3033c0cfc
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cfc0ef0c8c0e33383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 534493497
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fd30380f100c0c3030f003d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 9558493497
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f4c0ef00c0f100c0c3030f003d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 11286493497
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0fd303bc3333f00f100c0c3030f003d
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 24086493497
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2454493497
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3df3c403d03c4cfcf3f0cf130f0cf0f3c0c3000c3030f0c3c3c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff33bc33f03bffd3038cce0ff4cfdf3f7f3d0cf4f3d03f4ffd
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 8854493497
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 10134493497
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f133f3cfc00f7cf030f3c3000c0c3033c3c3c
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03cccefff4c0ef33bcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 11414493497
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 15254493497
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d33f3cfc03c7cf030f3c3000c0c3033c3c3c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f3038ccef3383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 19094493497
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7cfc03c403df3c0c3c00c0c3033c0cfc
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccef33bc333ff7ffdfcf40fd0ff4c0e
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 21654493497
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 22934493497
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3df3f00f100f4c3cf0f0cf000c0c30f3c0cfc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fcc0e333bcce0ff4ffd03f4cfdf3f7ffd
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 24214493497
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f30380fd0ff4cce00f4cfc03c4cf000c0c3030f033d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 10198493497
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f133f3cfc00f7cf030f3c3000c0c3033c3c3c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc33fff4c0ef03fcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1303133577
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c3030f3331
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30380cec338cc2c0f40fdc3f7cc2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 7703133577
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec03c0fd3308c0e0cc40f100c0c3030f003d
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 14103133577
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c3030f3331
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30380cec338cc2c0f40fdc3f7cc2
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 20503133577
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4ffc0cc40f13fc0c3c00c0c3033c0cfc
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0f3b03fc3fcc0e0ff4cc23f080ce
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 21783133577
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33c4ff100f4331f3f0ffcfff00f1
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3308fc230383fd3cf40fd33f4ffd
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfce333bcce0f3bfce
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 23063133577
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec0fc0fd3308c0e0cc40f100c0c3030f003d
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1304733577
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fcffc303c30f0cf0f3c0c3000c3030f0c0ff0
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cf1f3c403dfff0331f3f33fc3ff00f1
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23fc8ffdfff4cf233f7cfd3cf7f3d03f43fd
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cfceff3bc0f333bcce303bc0e03383ce
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 7704733577
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef03c0fd33c8c0e0cc40f100c0c3030f003d
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 8984733577
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf433103c4ffc33f3cfcfff0c3c3fc3ff033c003030c3c30f3c3c3c
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33c3ce0338cce3f38ff23ff4cf233f433d3cf40fd0ff4c0e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 10264733577
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef03c0fd33c8c0e0cc40f100c0c3030f003d
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14104733577
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403d0cf4331f3f0ffcfff00f1
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efff4cf23fc83fd03f4cfdf3f4ffd
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcfce333bcce0f3bfce
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 20504733577
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf433103c4cfc00c0c3030f0ffc
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc0ce33c8ff230383ce
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 21784733577
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf433d0cc4ffcfff00f133f0c3cf0f0cf000c0c303fc3cfc
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcfce33383cef0fcff23038ffd33f43fd33c80ce
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 23064733577
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf4ffc0cc40f13fc0c3c00c0c3033c0cfc
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3ce3f3bc3f30380ce0ff4cf23fc8cce
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 8984733597
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf433103c4ffc33f3cfcfff0c3c3fc3ff033c003030c3c30f3c3c3c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03c0cff33cff23ff4cf233f433d3cf40fd0ff4c0e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 11670493597
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f4c0e0c0c0f100c0c3030f003d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 18454493597
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef00cc3f03c403d00c0c3030f00fd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 19094493597
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f43fd3cf403d0cf7f3df3f0c3c33f0cf000c0c30f3c00f1
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330fcccefff4c0ef33bc3f
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 23064733597
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd0ff403d0cc40f10cf4c3c33f0cf000c0c303fc0ffc
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3ce3f38c0e0fc8ff2333bc3f
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1047141217
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc023038ffdf3f43fdfff7c3d03c403d30c403033c3cf0f0c4cfd
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1303461397
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0230380f100c0c0c30c403d
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 3863461397
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000bc0230380f100c0c0c30c403d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 7703461397
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0230380f100c0c0c30c403d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 10263461397
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000bc0230380f100c0c0c30c403d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 14103461397
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30c7c3103c4c0c00c0c30f0c3c0c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f303803f30ffcfdf0f40fd33f7c02
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 15383461397
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230380f100c0c0c30c403d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 21783461397
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230380f100c0c0c30c403d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 23063461397
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3038f0e030bc02fc0bcc203c4c313cc4c0c00c03303c3003d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 2583461597
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0230380f100c0c3c30c403d
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 7703461597
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cff30bc02fc08c0e03c4c313cc4c3c00c03303cf003d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 10263461597
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cff308302fc08c0e00f4f3103c4f3c00c0c3c30c7c02
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 14103461597
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0230380f100c0c3c30c403d
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 15383461597
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff303bc3df0080ff00f7c3103c7c3c00c0c3c30c4c3d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 16663461597
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0230380f100c0c3c30c403d
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 20503461597
noncomputable def c273tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x6efaedadb17bd9b6b6c6ef66dadb17bebb6b6c00b00654f002d9b6b5c0000000c00001544300000ad10c0002ebb6b5c
noncomputable def c273tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1120b15000003140400110c5010000082c557bc0999746ef00c65d17bc0499746ef01265d1bbc099974
noncomputable def c273tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101938567540) c273tlll c273tllr
noncomputable def c273tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xb5c6565816ef66d8de57bebb63796efaed8de402eb8173d00b5513c8402eb44f2100b5605cf57bd9b6379
noncomputable def c273tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xb5ed7af956ef6606e357beb81b8d6efae06e36f6edae581bdb4999606f6e6665812d7b6b96057bd981b8d
noncomputable def c273tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 203688404353) c273tlrl c273tlrr
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 738201377) c273tll c273tlr
noncomputable def c273trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x50002039bbc049da16ef0267684b3c000602bdb9a8be557bc019da12d71a8be56f6cca2f95bdb4a8be55bbc031da1
noncomputable def c273trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b9404a866bdd000992979401a8566e500ca198b3c656046005ad1203af74000c1abdd00048c8b3edae046
noncomputable def c273trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 357845006) c273trll c273trlr
noncomputable def c273trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f8edae0b6be331982daf8d2660b6be399982d9796bb5eaebdd0009a697959b5eae6e566d7ab9b96bb5eae
noncomputable def c273trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f6edaedbf2d7999b6fef6e666dbf2d7b6bb6fcb5d266dbf000b6b44bcb5cc66dbfbdb319b6fef6d266dbf
noncomputable def c273trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 6639919) c273trrl c273trrr
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 118447777894) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 203723091861) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0xaed66db6b026999499319195012ad155100c006000), (unpackWindows 6 2 6 0x6ef5efbdb2d700b000), c273t⟩
theorem c273tlll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlll.values = true := by
  decide +kernel
theorem c273tllr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tllr.values = true := by
  decide +kernel
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101938567540) c273tlll c273tllr (by decide +kernel) c273tlll_closed c273tllr_closed
theorem c273tlrl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlrl.values = true := by
  decide +kernel
theorem c273tlrr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlrr.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 203688404353) c273tlrl c273tlrr (by decide +kernel) c273tlrl_closed c273tlrr_closed
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 738201377) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trll.values = true := by
  decide +kernel
theorem c273trlr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trlr.values = true := by
  decide +kernel
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 357845006) c273trll c273trlr (by decide +kernel) c273trll_closed c273trlr_closed
theorem c273trrl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trrl.values = true := by
  decide +kernel
theorem c273trrr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trrr.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 6639919) c273trrl c273trrr (by decide +kernel) c273trrl_closed c273trrr_closed
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 118447777894) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 203723091861) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 21783461597
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d0fc403d30f7c3103c7c3c00c0c3c30c4cf1
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0e33380fffff7c02f3f43fd3ff4c0e
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 23063461597
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0e3c383c2fc0bcc2ff0803d3cc40f13cf00300cc0c3c30c7c02
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 10647941217
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0ef00800e000c03d0008c3100c003103c4c02
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 11287941217
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cf10fc403d30c7c3100c00f000c40f1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccce00cc00f0038c0e0008c02f00bc0e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 11927941217
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3038003003c03d00c0c3103c7c02
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 12567941217
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33c43f100f7c3100c00f030c40f1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fc0e0cf7c023038cce
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 23447941217
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200f7c02fc08f3100c0c310cc40f1
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0cef308c0e3c38303
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 24087941217
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc7c3100c00f030c4331
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3df3c43f100f7c3d
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c3bcc2fc080c23308c0e
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f333bcce0ccfc3f
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 24727941217
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0eff08c0e0f0ff0200f7c023cc40300cc0c3103c7cc2
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 25367941217
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf433d3cf4c3dffc403df0f43f133c7cf1f0c40300fc0c3103c4ff1
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccfceff38cce303bc0ef338c3f
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 408741537
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c7c31fff0c3103c43fc33f3cfcf0f00300fc0c3c03f0ffc
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033f3bfce3338c0ef03bccefcf433d3cf4c3dffc403df0f7c32
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 408741577
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303d3c0f7f0f10c3c4f0f1000f4f031fc0c7f03c000c0f03c0c0c400f1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cefc00c30ce3c03bf00e3c338f032fc0c8f33d00cf4333dfccf4300e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1048741337
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d3c0c83c313ff303031003c4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff3ffccff0f3ff3cff033ff0cc300e3ccc8ff320f03bf333
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1048741357
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03c4cf1f3c4c3100c0cccf333c31
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ef03bf3df0f433d3cf7c32
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1048741537
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf1fff03fc3ff0cfc00c03f0f3f0c31
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fcef0c8f3dfcf7c3d00f4c3d0cf4c0e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1048741557
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc323038ffdf3f43fdfff7c3d03c403d30c403033f3cfcf0c4cfd
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1048741577
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333d3c0f7f03dfcfc433f13cfc4003d3c3c7f031003c7f0fc000c0f0fc0c0c7f0f1
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333cf3bf3cefc33bf00e3c33833cefc0cbff3d3c0c83f3dfccf40f3d3fcf4300e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1176741217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c403d30f40f100c0c31f0c4cf1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338c0e3cf7f3df0cbc0e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1305061397
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc30c70f000c00f03333c31
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fccef038cce0c3ff3df0c833d30f7c3d3cf4c0e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 2585061397
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc3230380f100c0ccc30c403d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 3865061397
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f330c31f0c7ff000c03f03fc0ccc
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf7ff1f3c43f13fc403d
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c80f2c3c8ffd33f7cfd0ff7ffd
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fff3830f3c3fcce303bc0e3338fce
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 7705061397
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3830fffcbf32f3c8c0e00f4f3103c4fcc00c0ccc30c7c32
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 14105061397
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c403d3333ccc00c0cf0f3c0c31
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f303833f3cffffdf3f43fd3ff7c32
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 15385061397
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c3100c0cccf333c31
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc0e30f7c3df0cbc0e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21785061397
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3833fffcbf32f3c8c0e00f4f3103c4fcc00c0ccc30c7c32
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 2585061597
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c0cfcf3f3c31
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0e03f70fdf0c83cf
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 7705061597
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3038f0ef3cbc32fccbff203c4c313cc4cfc00c03303ff003d
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 14105061597
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3230380f100c0cfc30c403d
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 15385061597
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0c8cfdf3f4c0e00f7c3103c7cfc00c0cfc30c7c3d
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 16665061597
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cf1f3c403d30c7c3100c0cfcf3f00f1
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcce0ffcfff303bc0e3cf7f3df0c8cce
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 21785061597
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf7c3d0cf403d3fc7ff130f7cf103c4cf130c403033f3cfcf0c43f1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3f38ccef33bfce303bffdf0c83fd33f7cfd3ff7c0e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 23065061597
noncomputable def c305tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x87958bdef000076e40000000003281000006d4e328103def000076e40000000000180000003b6a71800000f000076e47bdef000076e4
noncomputable def c305tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf3b6b28bd8c5ef00007ca9000003b6b28bd045ef00007ca90000f00000ca10000f3b6a7ca17bdef00007ca97c5ef00007ca9
noncomputable def c305tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1833863061) c305tllll c305tlllr
noncomputable def c305tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7be2f3b6b28bd8c5ef3b6b28bd0022f3b6b28bd03e2f3b6b28bd045ef3b6b28bd03def3b6b28bd7bdef3b6b28bd8bdef3b6b28bd7c5ef3b6b28bd
noncomputable def c305tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8bdf13b6b28bd03df13b6b28bd7bdf13b6b28bd000113b6b28bd0462f3b6b28bd7c62f3b6b28bd8c62f3b6b28bd001f13b6b28bd
noncomputable def c305tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2460909883304125) c305tllrl c305tllrr
noncomputable def c305tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2127005690045) c305tlll c305tllr
noncomputable def c305tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8c6313b6b28bd8be313b6b28bd046313b6b28bd7c6313b6b28bd03e313b6b28bd7c5f13b6b28bd8c5f13b6b28bd002313b6b28bd7be313b6b28bd
noncomputable def c305tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x23101db5cc97c5f101db5cc98c5f101db5cc98bdf101db5cc9001f101db5cc903df101db5cc97bdf101db5cc9045f101db5cc9
noncomputable def c305tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73045597385) c305tlrll c305tlrlr
noncomputable def c305tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1ef01db5cd97bdef00000cd98bdef00000cd97c63101db5cc97be3101db5cc98be3101db5cc90463101db5cc98c63101db5cc9
noncomputable def c305tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7c62f000ea7e58be2f000ea7e50462f000ea7e503e2f000ea7e57bdef000ea7e58bdef000ea7e50022f000ea7e57be2f000ea7e5
noncomputable def c305tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 68096707438565) c305tlrrl c305tlrrr
noncomputable def c305tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 68380205472969) c305tlrl c305tlrr
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 76902386313405) c305tll c305tlr
noncomputable def c305trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1101dba7e58c5ef000167e50000f3b6b67e5001ef01dba7e5045ef000167e503def000167e57bdef000167e58bdef000167e57c5ef000167e5
noncomputable def c305trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3e3101dba7e58c5f101dba7e50023101dba7e5045f101dba7e503df101dba7e57bdf101dba7e58bdf101dba7e57c5f101dba7e5
noncomputable def c305trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2134629918693) c305trlll c305trllr
noncomputable def c305trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8be2f000edce90022f000edce903e2f000edce97be2f000edce98c63101dba7e58be3101dba7e50463101dba7e57c63101dba7e503def000edce9
noncomputable def c305trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7bdf900000b1e000050000040e000053b6a740e7bdf9000003827c62f000edce98c62f000edce9001f9000003820000001db5382
noncomputable def c305trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77167678381289) c305trlrl c305trlrr
noncomputable def c305trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2179442530822117) c305trll c305trlr
noncomputable def c305trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7bdef01db593e0000f01db593e001ef01db593e03def01db593e7c5f900007536001f901db5b1e7bdf900007536045f9000075368c5f900007536
noncomputable def c305trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x462f01db593e7be2f01db593e8be2f01db593e0022f01db593e045ef01db593e7c5ef01db593e8c5ef01db593e03e2f01db593e
noncomputable def c305trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2460634039671102) c305trrll c305trrlr
noncomputable def c305trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7c639000edd568be39000edd5604639000edd5603e39000edd568c62f01db593e03df9000edd5600239000edd567be39000edd56
noncomputable def c305trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8c5ef000edabf045ef000edabf7c5ef000edabf7bdef000edabf00000000edabf001ef000edabf03def000edabf8bdef000edabf
noncomputable def c305trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469747930094934) c305trrrl c305trrrr
noncomputable def c305trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2188230033889598) c305trrl c305trrr
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2460676958194462) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2469704980408293) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1db5000ed3b6a70000700000), (unpackWindows 31 4 5 0x8c6317c631046318be317be3103e31002318c5f17c5f1045f18bdf17bdf103df1001f1000118c62f7c62f0462f8be2f7be2f03e2f0022f8c5ef7c5ef045ef8bdef7bdef03def001ef0000f00000), c305t⟩
theorem c305tllll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tllll.values = true := by
  decide +kernel
theorem c305tlllr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlllr.values = true := by
  decide +kernel
theorem c305tlll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1833863061) c305tllll c305tlllr (by decide +kernel) c305tllll_closed c305tlllr_closed
theorem c305tllrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tllrl.values = true := by
  decide +kernel
theorem c305tllrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tllrr.values = true := by
  decide +kernel
theorem c305tllr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2460909883304125) c305tllrl c305tllrr (by decide +kernel) c305tllrl_closed c305tllrr_closed
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2127005690045) c305tlll c305tllr (by decide +kernel) c305tlll_closed c305tllr_closed
theorem c305tlrll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrll.values = true := by
  decide +kernel
theorem c305tlrlr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrlr.values = true := by
  decide +kernel
theorem c305tlrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73045597385) c305tlrll c305tlrlr (by decide +kernel) c305tlrll_closed c305tlrlr_closed
theorem c305tlrrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrrl.values = true := by
  decide +kernel
theorem c305tlrrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrrr.values = true := by
  decide +kernel
theorem c305tlrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 68096707438565) c305tlrrl c305tlrrr (by decide +kernel) c305tlrrl_closed c305tlrrr_closed
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 68380205472969) c305tlrl c305tlrr (by decide +kernel) c305tlrl_closed c305tlrr_closed
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 76902386313405) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trlll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trlll.values = true := by
  decide +kernel
theorem c305trllr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trllr.values = true := by
  decide +kernel
theorem c305trll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2134629918693) c305trlll c305trllr (by decide +kernel) c305trlll_closed c305trllr_closed
theorem c305trlrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trlrl.values = true := by
  decide +kernel
theorem c305trlrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trlrr.values = true := by
  decide +kernel
theorem c305trlr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77167678381289) c305trlrl c305trlrr (by decide +kernel) c305trlrl_closed c305trlrr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2179442530822117) c305trll c305trlr (by decide +kernel) c305trll_closed c305trlr_closed
theorem c305trrll_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrll.values = true := by
  decide +kernel
theorem c305trrlr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrlr.values = true := by
  decide +kernel
theorem c305trrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2460634039671102) c305trrll c305trrlr (by decide +kernel) c305trrll_closed c305trrlr_closed
theorem c305trrrl_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrrl.values = true := by
  decide +kernel
theorem c305trrrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrrr.values = true := by
  decide +kernel
theorem c305trrr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469747930094934) c305trrrl c305trrrr (by decide +kernel) c305trrrl_closed c305trrrr_closed
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2188230033889598) c305trrl c305trrr (by decide +kernel) c305trrl_closed c305trrr_closed
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 3) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2460676958194462) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 3) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2469704980408293) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 10649541217
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc803d30cbc3230c4f3100c033000c40f1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c3033cccf303830efccbcf2ffc8f0e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 11289541217
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7f3103c4cf130c7c3100c03f000c4f31
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cf4f3dfcf4c3d3fc7ff100f7c3d
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3bc0e0c38f0ef3cbff20cc8f32fcc8c0e
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0f3f338fceff380cf
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 11929541217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf3c3bff23038003fcc803df0c8f3100c0c3103c7cf2
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 12569541217
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1f0c4f3100c00f030c7f31
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323cf7f3df0cbc3dffc403d30f433d
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcce3f3bfce3c3bf0effc8c0ef038cce
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 23449541217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c803df0cbf320cc4f3100c033030c40f1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3ff3038f0e0fc8ff2ffc83ce
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c311M : Machine 4 := unpackMachine4 24089541217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf7c3d0cf403d3fc7ff130f7cf103c4cf1f0c40300fc0c310cc43f1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcffff383ce3f383f33338c0ef0383f2f0c8cf23fcbcce
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 24729541217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf0effc8c0e0f0ff3200f7c323cc40300cc0c3103c7cf2
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 25369541217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433d00f4ff1ffc4c3df3c40f133c4c3100c03f0f0c43f1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3f333fc3ff3f38ccef338c0efcf7c32f03bfce
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 8279149217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0200c00f100f4c0e
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 21079149217
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fccce3308c0ec00c3fd00f433d03c403003c0cf00fc4c02
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 2327149217
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccec0cccc2cff4c02303b33dc0f433dc3c403033c00f100f43fd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 15127149217
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d00f703d0cf40f100c0c3033c30f1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3038ccec0ccc02c3f43fdcff4cc2
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 8919149217
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33038c023c080f100c033000f4f0e
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 21719149217
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d0cf43fd3fc00f100c0cf00fc03f1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3f3b0333f08c0e3338cf3
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 1048749337
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc0e3c3bf3330c80f100f4ccc00c030c3f30f32
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1048749377
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38c0e0c3bc3330c80f100f4fcc00c0ccc00c4f32
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 2456749217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d33c7cf100c303003c403d
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cccef33bc33f3c8c0e30cbc3233cbc0e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 15256749217
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d00f4c3d00c3c3003c7c3d
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccef33bc33f3c8c0e30cbc3233cbc0e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 151477277
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c700c00c30300033031
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03303bc0e300c002c0f4c3df0f4c02
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 151477377
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0c00c00020c00b3002300c400f1000c0000c30030003d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 151477397
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03303b03d3008003c3c703103c700c00c000c00c403d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 151477557
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300cc02c0f4c3df0f4c0e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 151477577
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f4cc3d000f40cf1333c4c03d003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc0c30030cc3b330ecc00f3cc20c0380cc20c30b30c20f30b300e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 151477597
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3300cc0230380c300f40f1c3c703c00c003cc0c703d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 23192277217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc03330cc0e33f4c32333833d00f703d03c4030f0c3031c3c733d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 24472277217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd30c8cfd03f70fd0ff70f100f703100c3c3003c703d
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfffc3fccff0ffcc3ff0ff3c3300c3c33f0c0ff
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 153077377
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d00fc4003d300f4cccc300c4c0cc000c00cf00333000f1
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc3cc00c30c3cc30c30ce0f33b333200cc833320c0383003
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 153077397
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300cc32303830300f40f1c3c70cc00c00ccc0c703d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 153077557
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1c0c40f100c00fcc3f30f1
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cccef338c03fcf4c320cf733d3cf4c0e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 1433397217
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1cccc4f331003c7c031000c0c030300c43331
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcf7cf3d0fcf40f3d000f4303dcc0f4cf3d
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0338f00e3033bf0f2f03f730323c3c8300e
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03f33c33cf0cf003ccf38f3ce0c00c33c3
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 14233397217
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fdcc3f4cf3d000f40f3d303f43331cccc7f030000c0f030300c400f1
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0ff33c30c00c33c3cc0fcc0ce0cf38f0f2fc3f730320c03b33ce
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 2777077217
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccfcff7032303803dc0f40f100c0cf0c3c43fd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 15577077217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff303bffdc0c8c030ff403df0f7cf000c0cf003c4ffd
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 16857077217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4c3df0f40f100c0cf0f3c003d
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffc0efff70323038c03
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 18137077217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff300f032303bc033ff403d0ff7cf000c0cf003c7ffd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 21977077217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc0c8c0e300c03d00c0cf003c43fd
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 408277577
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f3c0cc40f1f0f033c00c003c30f0f3c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33338c033c0cf0e03c8cf230380ce
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 408437577
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d30f40f100f7c3dfcf033c3cf0c3c00c003cf0f0331
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf03300fc03fc0c0ce3338c0e03c8cf23c3bcce
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 23576277217
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc323cc8cfd00f433d3ff7ff000c7f3000c3c30f3c00f1
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f330cfc3fcfcfce300cf0e303830e3338f03
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 24856277217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c403d33f4ff000c3c3033c0031
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0fccff0ffcc030cc800e30383c3
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 8406517357
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f4c0e30cc0f100c3c30303003d
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 10966517217
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0e30cc03d00c3c3003c4cfd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 21206517357
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3d3333ccc00c3c30f0300f1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3ccc0efcf4cfdf3f4c33
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 23766517237
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d00f4c3df0f40f133c7c3000c3030f033cf1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0fcc33f0cccf3f038cce33f7cfd303bcce
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 23766517337
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3f3338cfd3038c3300f7c0c03c400c00c3c30303033d
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 23766517357
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d03c403d00c3c30f030c3d
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cfccef3f4c0e3338c33
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 23766517377
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f3038cce30cc03d0cf7c0c00c3c3003c4cfd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 23766517437
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf40f100c3c30f0f003d
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cfccef3f4c0e3338c33
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 23766517497
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf40f100c3c30f0f003d
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc333038ccef33bc33
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 23766517537
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3333ccff33038cce00f433d33f4fce
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 23766517557
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f3038cce30cc03d0cf7c3c00c3c3003c4cfd
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 23766517577
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f3038cce30cc03d0cf7c3c00c3c3003c4cfd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 25046517257
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ef3f73fdc3f403dc0f4cfd03c4fccff30ccc00c3c30f3330f1
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 25046517457
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7c3d33f7cfd3ff00f100c3c3033f003d
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30cfc330fcccff
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 791477337
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03df008c0ef033c3100c000c30300f1
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 791477377
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f100f7c0c00c000c3030031
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cc00e0008c02f008c0e
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 791477577
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313cf3f3cf0c7c3c00c033030f033c
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d03c7cf100f7c3d
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c3bcc2fc080c23308c0e
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfc33333bcce30ccf33
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 23832277217
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d03c403d00c3c30f0c7c3d
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cfccef0c8c0e3338c33
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 25112277217
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd3ff40f100c3c30f0c403d
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30cc3f3f0ffcff
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 793077337
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff31003c4fc313ff30f0313ccc4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc3c33fffc8300e0f03bf0f2ff3cbf332fc0cbfc32ffccbf3f2
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 793077357
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccc0efcf7c3230cc33d00f7c3df0c40303333ccc03c4f3d
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 793077377
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3d0f0f4f03dfc3c4003dfc0f7f031003c7f0cc000c0f0cc3c0c4f0f1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff3330c0cff0330cccc330e3cc38300eff0f7f032fc03bf30e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 793397217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfcce3038cce30cff3d0cf4f3d00f4030f0c40f1f0f7c32
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 855477337
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc0230380f100c000c303003d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 855477377
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038c33300bc0200380f100f4c0c00c000c00c4002
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 855477537
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c4ffcfff03f1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3f0cffce30cccf3f33bc0e333bc023cf7f3d3038fce
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 855477577
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020cc40f100f433c00c033030f0f3c
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0ce30ccc0e0308cc2f308f0e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 23896277217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d00f4c3d00c3c3003c7c3d
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3333cfcf3333bccef0c8c0ef038c33
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 25176277217
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce303bc0ef3f7f3d33f7c320cf4c3df0f40f100c3c3000f4f3d
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcff0fcccf3f3ccc333f3bfcef0ccff3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 857077337
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf33303bcf2ffc8f0ef0c80f100f4ccc00c030c3f33f32
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 857077377
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7fcc00c40f13333ccc00c00f00330fcc
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc8f3d30f7c3d0cf7f3d
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce3c3bf0e333bc0ef3cbff2303830e
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf33ff38c33f0cff33
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 857077537
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d30f43f100f7c3dfff03fc3ff0cfc00c03f0f3f00f1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf330cfc33f3cfcce3f3bc0ef0c8c0e333bfce
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 857077577
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c323cf7f3df0f403d30f433d03c43fc0cc4cfc00c03f0f3f03f1
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3f0cffce30cccf30f38ccef338c0e0fc8ff2f038fce
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1046837357
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f308c0ec0f70f100f4cc2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1048277357
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf100f4fccff303313333ccc00c3c0c03303cc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf33fc8c0e0cf4f3d33c8c33
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1046837377
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330c08c0e03c4030033003d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1048437377
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c43ccc3f330f0cc000c000cc0c3300ccc
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f4303d3c0f4fcf10c3c4f0f10f3c4003d
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c382tll c382tlr
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccc33333ccccf033fcc383033fc0cc330efc038030e0c038fc3d00cc833323c038f30e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 11286517437
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfd3038c3303f00f100c3c3030f003d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 24086517437
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c403d0ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0ffcce30cccf3f3f4c0e3cf7f3d33f4cce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1048277577
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf100f4ffcfff033133f3cfc00c3c3c03f03fc
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfce30cccf33038cce33c83f23fc83ce
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1174677257
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc70f31c0cc4c331f0cc7c0ccc00c4c00c000c0c030303300331
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4303d0c3c730f1000f7ff31003c73f31f3cc43f313fcc700f1
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c386tll c386tlr
noncomputable def c386trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf08300e0cf0b33c23cf0830020c308c33d00cf7033df0cf730c2
noncomputable def c386trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f3f0f3830333c0cc03cec0f3830ce0033b00cecc338c3ce
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trl.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trr.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1174677297
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f3103c70f10cc733100c000cc030f31
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33033b0ce00cfcc2030b0c23308c0e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1174677497
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0cec33bcc2c0f4cc2303b0f1fcc40f1ccc4030c0f03313cc403d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1174837217
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33033b0cef30b03d3308c0ec3c7f3103c733100c03313cc403d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 2455157217
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f0ce30ccc0e330bcc2033803d03c70f13cc40300cc7331fcc703d
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 15255157217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd03c70f100f73313cc7c3000c0c300cc7f31
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff0ce30cf03ff308c0e33f7cfd33080ce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 1176277237
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ccff330ccf3303ccc033c0c00c303000300cc
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cf100f703d03c70f1ccc4f31fcc4cf1
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33bff2303bc0e33cbcf2ccf4f3dfcf4ff2
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf33f3bfcef3383cecf38c33
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1176277297
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303330cfcf230380ce03c403d00c3c0c0cc4cf2
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1176277337
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30cc03d33c8c0ef03033100c000c30300f1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1176277357
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33c803d30f433dff3033100c3c0cf3300f1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf30f38fce30380ce3338c33
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1176277377
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333c8c0e03380f100c3c0c0cc403d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1176277537
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff033133f3cfc00c03f0f0f03fc
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce3f38c3330380ce0cf4cf23fc8cce
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1176277577
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c403d0cf7ffc00c3c3cf3f0331
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc3ce30380ce3338fce
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 15256757217
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3f33c8c0e033803d33f433100c3c3003c7cfd
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 11480277217
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c3200f4cfd0ff7cf000c7f3000c3c3033c00f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0ffc3c0cf3c38c333cc8c0e0c38f33
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 150709297
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc430ccc30031c3c000c00c3030ccc300c
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf4c020cf733d3cf4f02
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcce000c303033b0cef038f0efc38cce
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 470709297
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc430ccc30031c3c000c00c3030ccc300c
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ff1ffc403dc3c4cf13cc7f3103c7cf1
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f308f02030b0c23cf7f3df0f433dccf4c02
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcce000c303033b0cef038f0efc38cce
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 790709297
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc430ccc30c31c3c000c00c3030ccc300c
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf7c020cf733d3cf7f02
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcce00cc333033b0cef038f0efc38cce
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 854709297
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc430ccc30331c3c000c00c3030ccc300c
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf4c020cf733d3cf4f02
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcce00cc333033b0cef038f0efc38cce
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1046709297
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c43f100f400c00c00f00fc030c
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccfce3038f0e3338033
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 86709497
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc433cccf0331c3c003c00c3030ccc303c
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3fc7ff100f4cf1fcc40f1c3c7cf1
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0c2330bcc23cf7f3df0f433dccf40c2
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3f338c033c0f0ce3c3bf0e0338cce
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 150709497
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc433cccf3031c3c003c00c3030ccc303c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf4c020cf733d3cf4f02
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fcce300cf03033b0cef038f0efc38cce
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 214709497
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e300f0c2c0080c2330b0f100f703c00c003c03c703d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 534709497
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c310cc7031ccf003130c403cc0f333000c3030c3c033c
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dffc403dc0f4cf1f3c40f13cc7f31c3c4ff1
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec038cc2030b0c2f30bc023c0bf3dccf4f3d300bf02
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc3333bcce300ff0e033b30ef03830e3c3b0ce
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 790709497
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc433cccf3c31c3c003c00c3030ccc303c
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf7c020cf733d3cf7f02
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcce30ccf33033b0cef038f0efc38cce
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 854709497
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc433cccf0331c3c003c00c3030ccc303c
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c411tll c411tlr
noncomputable def c411trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf7c020cf733d3cf7f02
noncomputable def c411trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcce30ccf33033b0cef038f0efc38cce
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trl.values = true := by
  decide +kernel
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trr.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1174709497
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c003cc0f3331
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330380cec338cc2c0f40c2c30bcc2
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 2647189217
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f303b0c2330b003300803dc0f40f100c0031c3c40c2
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 3287189217
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02030b03d03f70fd03c70f100c0c3000c403d
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf3f08c0e33083c2cf0b033
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 4567189217
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02030b0fdc0f40fd00080f1c3c403100c0c30c0c403d
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc0cc00fc03c00e303b3c233083c23f08033
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 5847189217
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2303803300f40fd00c0c3003c40c2
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 9047189217
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c0031c0c7c31
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f303b003003ccc2f0080c2c30bcc2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 9687189217
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f703d03f70f1fcc40f100f7331f0c4331c0c403030c003130c4f31
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cfc0cffc2303800fcf0bcc20f0b0c2f0080c23308fc2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 14103189237
noncomputable def c419tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c419tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccfc0ff00030c0c
noncomputable def c419tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c419tlll c419tllr
noncomputable def c419tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc73ccc330ccc0f30fcc
noncomputable def c419tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ff1ffc43f1c3c4cf1f3c73f1
noncomputable def c419tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c419tlrl c419tlrr
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c419tll c419tlr
noncomputable def c419trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf40fdc3f733d30f7c3d0cf4f3d
noncomputable def c419trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0b3c23f0bcc2030b0c233083c2
noncomputable def c419trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c419trll c419trlr
noncomputable def c419trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f38ccef3380cef038f0efc3b0ce
noncomputable def c419trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c419trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c419trrl c419trrr
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tlll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlll.values = true := by
  decide +kernel
theorem c419tllr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tllr.values = true := by
  decide +kernel
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c419tlll c419tllr (by decide +kernel) c419tlll_closed c419tllr_closed
theorem c419tlrl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlrl.values = true := by
  decide +kernel
theorem c419tlrr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlrr.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c419tlrl c419tlrr (by decide +kernel) c419tlrl_closed c419tlrr_closed
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trll.values = true := by
  decide +kernel
theorem c419trlr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trlr.values = true := by
  decide +kernel
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c419trll c419trlr (by decide +kernel) c419trll_closed c419trlr_closed
theorem c419trrl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trrl.values = true := by
  decide +kernel
theorem c419trrr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trrr.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c419trrl c419trrr (by decide +kernel) c419trrl_closed c419trrr_closed
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 14103189437
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfcf0f3ff030f0f3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdfcf40fdccf703d0cf4f3dc3c7f3103c7331fff03313cc403d
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0eff08c0ecf0bcc20f08fc2c30bffd030b3fdf3f43fd3ff4cc2
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ffff3b3ce3f3bccec338cce0f3803f
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 14103189577
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f40c2c0f70f100f40fdfcc73313cc4c3c00c0c300cc40f1
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f033b0cec0fcfc2ff083c2330bcc2cf08c0e
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 15447189217
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc00c03ff30b0c23308c0ef00803dc0f40f100c0c31c3c40c2
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 16087189217
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0203f70fdc0f70f100f4c3dfcc73313cc4c3100c0c300cc40f1
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffc0cc0cec33803fff0b3c23f0bcc2c308cc20f08c0e
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 16727189217
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcc0ec308cc2c00f03d300b0f100c00f100f40c2
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 17367189217
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f4c02c3c403d00c0c3003c703d
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3f08c0e33083c2cf0b033
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 18007189217
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303dcc0f730f1003c430f1000f733313ccc40331000c0c0300ccc7f331
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00ff3003f03383003000fcf00e0033bf0c20c308f0c20c038c0ce
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 151989217
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303830300f403003c40c2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1559989217
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0c200c00f100f4c0e
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 8471989217
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f03383333c38c0ef03bf0e030803d30f40f100c033133c4cc2
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 21271989217
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc403d30f40f100c00f00cc4cf1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0338cce0cccf0e3308c0ef03bf0e
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 2199989217
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f7ff10fc4ff100f4cf10cc40f103c0030c0c3330c3c3cf1
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff03c30f0cccccef338cf3fc3bc0e3c38cc2fcf40c230380ce
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 14999989217
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd000f40f3d3c3f7fff0000c3f030fcfc000f1
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0c3cc3cf33c0fc3fce03308300e0cf380333
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 88309297
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec00ccf203cb0f2f3cb0f100f7c0c00c0c0c03c703d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1112309297
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3dffc7cf13fc403d03c7f0c0cc7c0c00c0c0c3c30cf1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf0f3f3380ce333b0333c38c0ef0380f23cf7f3d33cbf0e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 88309497
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c0cc7c3cccf0f3cc3c303c00c3030ccc0c3c
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403dc3c4cf13cc7f3103c7cf1
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c38cf2f3c8c0efcf40f20cf733d3cf70f2
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 472309497
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf40f100f4c3d3cf3f3c00c0c3cf0f0331
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cccef33bc033038f0efcf40f233c80ce
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 536309497
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e03c403030f003d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 792309497
noncomputable def c438tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331003c43f3c3fcf3f0313c0f0333c000c3f0300c0f0f33c
noncomputable def c438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f43f3d3fcf7ff3d3ccf7f33dfc0f4033d0ccf40f3d
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c438tll c438tlr
noncomputable def c438trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce3f338f0cefc3380cce033c83cf2fc0c800f20c3c8300e
noncomputable def c438trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcff0f33f3cffcf33c0cff0330cf38f3cefcf38f0f3
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c438t⟩
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tll.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tlr.values = true := by
  decide +kernel
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trl.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trr.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 856309497
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d37400001c0856d30d451f7515b4d45147dd4000551f3176d1d37400035c7400070d780b4d15b4c00d47dd4000080b6050100000000314040000317405010001c00084cf00000000003004dd1c00000c00015b0d78132c0056d47cc4d70000000020f15
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x15b4c00d7760c56d30d47dd3315b4d451f74cdb4dd5145147e6d37400d451f9b4dd0d45147e0074c0000748c00055e02db620056d451f3139b4dd0000d45e00015f3176d0800050000080e00001f317405800005e02d81e0056c351f313801d30035e076
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8636162) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x35e05147c351f7cc5c00d75145035140035147cc5e02c00080000c0000), (unpackWindows 7 3 6 0x74dd0056c56d30074c0007000140000), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8636162) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1176309497
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f0e333bc3303c803d0cf4f3c00c0c3c03c4c0e
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1304789217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433d00f4ff1ffc4c3d33c433103c733000c3030c3c3cf1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303cccef33bc0ffc3bc0e3c38cf2fcf40f230380ce
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 2648789217
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfb8014dac9dee00536b2615b8003ca101e00002aa77b8000aab90000000ca04000000a69500000000602a740000180add000006021538003ca1
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa9f20001438f0a800038200000534e08002800050edee0a6c9b56153800a6e5dee00539b5407829b26d53ee0a6c9b5615b800a6e5
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1080185644757) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ef6d93770b7bda9cddc2000ed93770807db64ddc2dc2a0029cd807da9cddc23c2a053647b70a814d91edc2a0002ea8fbda9cddc2
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef6a6ca0df7bd814e83701f6a6ca0dcfbda9b2837856e000100c003800a8373c2a053657b70a814d95e854e000100cfbd814e837
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830496681410) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2988357715214) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29b2029c05340050000), (unpackWindows 12 3 5 0xdef67dec07dc2b7dc2a78577b81f7001e10a9c0038000), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1080185644757) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830496681410) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2988357715214) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 3288789217
noncomputable def c443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33980077ac93e600029b573980000aa9ce60000eae4f980077ac900000029a561538003ba500000000602a7480001800000000ca040780000aa9
noncomputable def c443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc2a000143b30a800038200000534e08002800050e3e603bc9b573980ef26d53e6001b9b57398006e6d501e03bc9b54f0a8000382
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545495545557) c443tll c443tlr
noncomputable def c443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e73793730b39c8dcdcc2000f793730807cde4dcc2ce72053730807c8dcdcc2cc2a01de47807c814dcc23e720537308f9c8dcdcc2
noncomputable def c443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce723bca0df39c806e83701f23bca0dcf9c8ef28373e72002a0df39c800a837cc2a000dd7a1538000483000e002a0dcf9c806e837
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546802347202) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033611213086) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b8ef200dc00280018000), (unpackWindows 11 3 5 0x19ce4f9c80f9cc2a78573981f3001e10a9c0038000), c443t⟩
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tll.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tlr.values = true := by
  decide +kernel
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545495545557) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443trl.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443trr.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546802347202) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033611213086) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 3928789217
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f4c032000f430f1cc3c4303dfccc733313ccc40331000c0c0300ccc400f1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03f30033033bc0ce0c03c300e3c038f0f2003c830f2fc3c800ce
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c445M : Machine 4 := unpackMachine4 4568789217
noncomputable def c445tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9ba6002aee4f79800abb99de6000ea966e98003aa53de6000ea94ee9800abb9000106c1a5400041b028100000029a56f34800018000000000601d3480001800000000ca04ee98003aa5
noncomputable def c445tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf06c1b74059c1b06dd3de63ac2ee4ee98eb0bb99ba63ac2ee67798eb0bb9000e3ac2ee4f79c1b0bb99de706c2ee4ee9c1b0bb9000f06c2ee4059c1b0bb99ba706c2ee40598eb0bb9
noncomputable def c445tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2712674544569) c445tlll c445tllr
noncomputable def c445tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74dc000143af37000050e0000d834e0a7798eb06dd00000534e08002800050e9ba63ac1b740598eb06dd3ba63ac1b76779c1b06dd9ba706c1b74f79c1b06dd000e3ac1b74f798eb06dd
noncomputable def c445tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3bb60d9c2bceed83670807bb60d9c274dcd83670af37360d9c22ceed836708002b60d9c201dcd836709d3b80009aa0001583607807700009aabcee00026a8b37360d9c2
noncomputable def c445tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56678430) c445tlrl c445tlrr
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024821233373) c445tll c445tlr
noncomputable def c445trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cee01d6709d3b80759c2bcdc01d6708b3700759c274dc01d670807b80759c274ef583670807bd60d9c22cef5836709d37560d9c201dd5836708b37560d9c2bcdd583670af3bd60d9c2
noncomputable def c445trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74dd583613af37560d84e01dd583613af3bb60d84e000b5836138b37560d84e2ceed83613af37360d84e01eed836138b37360d84e000ad836138077360d84e74dcd836139d3bb60d84e
noncomputable def c445trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245787797954) c445trll c445trlr
noncomputable def c445trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9de6000120c003800a737bcee01d6138b3b807584e74ee01d6138ee98000483bcdc01d6138b37007584e74dc01d613af3bd60d84e2cef5836139d3bd60d84e01dc01d613807b807584e
noncomputable def c445trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf7980037579de6000dd5e7798eb07379ba63ac1cdcf798eb07379ba6000dd5e779c1b073701663ac1cde6e9c1b0737016706c1cdcee9c1b07373de706c1cdcee98eb0737
noncomputable def c445trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008404279) c445trrl c445trrr
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33242011726) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761321922) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xea3ac20d8560d6c1a00280018000), (unpackWindows 16 3 5 0xbceee9dcb3b80f79de67bce6e99dd3016779b9d37166e01dc001c0028000), c445t⟩
theorem c445tlll_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlll.values = true := by
  decide +kernel
theorem c445tllr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tllr.values = true := by
  decide +kernel
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2712674544569) c445tlll c445tllr (by decide +kernel) c445tlll_closed c445tllr_closed
theorem c445tlrl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlrl.values = true := by
  decide +kernel
theorem c445tlrr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlrr.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56678430) c445tlrl c445tlrr (by decide +kernel) c445tlrl_closed c445tlrr_closed
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024821233373) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trll_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trll.values = true := by
  decide +kernel
theorem c445trlr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trlr.values = true := by
  decide +kernel
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245787797954) c445trll c445trlr (by decide +kernel) c445trll_closed c445trlr_closed
theorem c445trrl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trrl.values = true := by
  decide +kernel
theorem c445trrr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trrr.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008404279) c445trrl c445trrr (by decide +kernel) c445trrl_closed c445trrr_closed
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33242011726) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761321922) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 5208789217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc0e33cbcf2c00f03d03cb0f100c00f100f70f2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 5528789217
noncomputable def c447tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331ccc0f30fcc3c3000c303030c0330
noncomputable def c447tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7cf100f70f13cc7f3103c4cf1
noncomputable def c447tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c447tlll c447tllr
noncomputable def c447tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4f3df0f433dccf7f3d
noncomputable def c447tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c447tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c447tlrl c447tlrr
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c447tll c447tlr
noncomputable def c447trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef3380cef038f0efc3b0ce
noncomputable def c447trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030f0033f3bfce000c303
noncomputable def c447trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c447trll c447trlr
noncomputable def c447trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cc0fcf0c00fc03fc0f
noncomputable def c447trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c447trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c447trrl c447trrr
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tlll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlll.values = true := by
  decide +kernel
theorem c447tllr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tllr.values = true := by
  decide +kernel
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c447tlll c447tllr (by decide +kernel) c447tlll_closed c447tllr_closed
theorem c447tlrl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlrl.values = true := by
  decide +kernel
theorem c447tlrr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlrr.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c447tlrl c447tlrr (by decide +kernel) c447tlrl_closed c447tlrr_closed
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trll.values = true := by
  decide +kernel
theorem c447trlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trlr.values = true := by
  decide +kernel
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c447trll c447trlr (by decide +kernel) c447trll_closed c447trlr_closed
theorem c447trrl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trrl.values = true := by
  decide +kernel
theorem c447trrr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trrr.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c447trrl c447trrr (by decide +kernel) c447trrl_closed c447trrr_closed
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 5848789217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c3f40f2c3c803dc0f40f100c0c30c3c40fd
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0f3038033cfc8ff2ffcb033
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 6168789217
noncomputable def c449tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c449tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7f310cc73313cc40f1
noncomputable def c449tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c449tlll c449tllr
noncomputable def c449tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4f3dfcf433dffc403dc0f733d
noncomputable def c449tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f23ff7ffd03c8cf2
noncomputable def c449tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c449tlrl c449tlrr
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c449tll c449tlr
noncomputable def c449trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef3380ceffc8c0e3c3b0ce
noncomputable def c449trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf0333f3bfce00cc333
noncomputable def c449trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c449trll c449trlr
noncomputable def c449trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cc0fcfcc00fc03fc0f
noncomputable def c449trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c449trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c449trrl c449trrr
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tlll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlll.values = true := by
  decide +kernel
theorem c449tllr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tllr.values = true := by
  decide +kernel
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c449tlll c449tllr (by decide +kernel) c449tlll_closed c449tllr_closed
theorem c449tlrl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlrl.values = true := by
  decide +kernel
theorem c449tlrr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlrr.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c449tlrl c449tlrr (by decide +kernel) c449tlrl_closed c449tlrr_closed
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trll.values = true := by
  decide +kernel
theorem c449trlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trlr.values = true := by
  decide +kernel
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c449trll c449trlr (by decide +kernel) c449trll_closed c449trlr_closed
theorem c449trrl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trrl.values = true := by
  decide +kernel
theorem c449trrr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trrr.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c449trrl c449trrr (by decide +kernel) c449trrl_closed c449trrr_closed
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 10328789217
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1f33c00031003c7c330000c3c030f30c3c0f0
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c8f33d0c0c8fc3d3cfc4003d3c0f4033d
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0f03bfc0efcc3bf00e033c8000e0c0380c0e
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c300f0f03cfc030f33bfcce3c00cf303
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 10968789217
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff430323c3f4003d03cf4fcfd000c7f3f0fffc3fc30000c3f030ffcc000f1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c3f0f3fcccf0333f0cc300f0cf380c0e0f038000e003c80cf20c0383fce
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 14104789237
noncomputable def c452tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c452tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c452tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c452tlll c452tllr
noncomputable def c452tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc73ccc333ccc0f33fcc
noncomputable def c452tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c452tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c452tlrl c452tlrr
noncomputable def c452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c452tll c452tlr
noncomputable def c452trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4f3dfcf433dc0f4c3df0f733d
noncomputable def c452trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcb0f23ff7ffd03c8cf2
noncomputable def c452trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c452trll c452trlr
noncomputable def c452trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef3380cef038f0efc3b0ce
noncomputable def c452trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c452trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c452trrl c452trrr
noncomputable def c452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c452trl c452trr
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tlll_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlll.values = true := by
  decide +kernel
theorem c452tllr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tllr.values = true := by
  decide +kernel
theorem c452tll_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c452tlll c452tllr (by decide +kernel) c452tlll_closed c452tllr_closed
theorem c452tlrl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlrl.values = true := by
  decide +kernel
theorem c452tlrr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlrr.values = true := by
  decide +kernel
theorem c452tlr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c452tlrl c452tlrr (by decide +kernel) c452tlrl_closed c452tlrr_closed
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c452tll c452tlr (by decide +kernel) c452tll_closed c452tlr_closed
theorem c452trll_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trll.values = true := by
  decide +kernel
theorem c452trlr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trlr.values = true := by
  decide +kernel
theorem c452trl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c452trll c452trlr (by decide +kernel) c452trll_closed c452trlr_closed
theorem c452trrl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trrl.values = true := by
  decide +kernel
theorem c452trrr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trrr.values = true := by
  decide +kernel
theorem c452trr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c452trrl c452trrr (by decide +kernel) c452trrl_closed c452trrr_closed
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c452trl c452trr (by decide +kernel) c452trl_closed c452trr_closed
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 14104789337
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf40f1f333fcc0cc403d
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3038f0e0338cf23ff7ffd03c8ff2
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0f38fceff3bc3f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14104789357
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d33f7c3d03c403d30f433d
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce3c380ce3338ff2fff40f233c8c0e
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14104789377
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdfcf4cfdf3f433d00f4c3df0f4f3d
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3c3bf0e0338c0e03c8cf23fcbc0e
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0f38fceff3bc3f
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 14104789397
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d03c403d0cf7f3d
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338c0e03c8cf23fc8f0e
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14104789437
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d03c403d0cf7f3d
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338c0e03c8cf23fc8f0e
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 14104789537
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d00f433d3cf40f13ff3ffc0cc43f1
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c0e3c380ce03c8cf2f3f4ffdfff4ff2
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0f38fceff3bc3f
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 14104789557
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d03c403d0cf7f3d
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338c0e03c8cf23fc8f0e
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 14104789577
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d03c403d0cf7f3d
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338c0e03c8cf23fc8f0e
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 14104789597
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4f3d03c403d0cf7f3d
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f38f0e33c8ff230380ce
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 15448789217
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e2da36fa4078b9cdbe901e34736fa4078a9b46dd01e34739b74078b68e6dd8dce0029b940788000ba9000146ea6763738003ca100000029a540000000180b9d0000060000000032810000e6ea674078b9ce6dd
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf46ea33c003800a8b7000ee6ea33c003b68dd46000ee737518003d1cdd468dce000100cf1bb68e7363c6ee739cd8f1bd1ce736b9f20001438000014d3820000dd4ce08002800050e3c6e0536878f1ba9b4736
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038174126978) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa374e6e94da368ea39ce739b46d1cd739a05340050000), (unpackWindows 5 3 5 0x1e3701e31b9c0038000), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038174126978) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 16088789217
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78e68dbe901e2e736fa4078d1cdbe901e39a39b74078b9ce6dd01e34739b740788f346dd8dce000f29400039ba99d000146ea674000000328100000000602e74800018000000029a540788000ba9
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d1ba8cf000e002a2dc003b9ba8cf000f9a37518003b9cdd46000f473751a37380004833c6f9a39cd8f1bb9ce7363c6f4739cd8002800050e00000534e0800037533823c6e01e6878f1b8f34736
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038174126978) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x51ba737401e479a668ea39ce73b346d1cd739a00280018000), (unpackWindows 5 3 5 0x1e3701e31b9c0038000), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038174126978) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 16728789217
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03dfc3c4003d3c0f400f1000c3c03000cc4f0f1
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f2003c830f23c3c8f0320ccf4f33dfccf7f032
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce0c338f0cefc338300e0f3c8fcf2ff3cbf00e
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33ffc0fc333f3ccfc303f3f33bfccefc00cf03f
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 17368789217
noncomputable def c465tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef9800abbd00010bc1a54ef98003aa59be6000ea9400042f028100000000601f3480001800000000ca04000000a695
noncomputable def c465tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9be6abc2ef4059aaf0bbd3be6abc2ef66f98eb0bbd000e3ac2ef40598eb0bbd3be63ac2ef4003aaf0bbd
noncomputable def c465tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678314806205) c465tlll c465tllr
noncomputable def c465tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e1781e000a0001439f37800050e0001585e078000014d38201670bc2ef4ef9c2f0bbd9be70bc2ef40005e0d382
noncomputable def c465tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1df585e709f3781579c2000b585e70807781579c27cde00026a8b3780759c27cde01d6708b3781579c2
noncomputable def c465tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078039466) c465tlrl c465tlrr
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009716157) c465tll c465tlr
noncomputable def c465trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77815784e01de01d6138b37807584e7cde01d6138b37de179c27cdf585e708002de179c201df785e709f37de179c2
noncomputable def c465trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cdf785e138002de1784e01df785e138b37d61784e7cde055e138002d61784e01df585e139f37d61784e
noncomputable def c465trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770813818958) c465trll c465trlr
noncomputable def c465trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9be60029f7e6f980037d73be60029f7c003aaf07b73be6000120e6f98000483000e0029edc003c2f07b7
noncomputable def c465trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9be70bc1f7c059c2f07df3be70bc1f7cef9aaf07df3be63ac1f7e6f98eb07df0166abc1f7e6f9aaf07df
noncomputable def c465trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24040376287) c465trrl c465trrr
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145300609102) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770902686146) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0bd61702ae01d61782af01d6000280018000), (unpackWindows 9 3 5 0x4df33be602cdf37966f01de001c0028000), c465t⟩
theorem c465tlll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlll.values = true := by
  decide +kernel
theorem c465tllr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tllr.values = true := by
  decide +kernel
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678314806205) c465tlll c465tllr (by decide +kernel) c465tlll_closed c465tllr_closed
theorem c465tlrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrl.values = true := by
  decide +kernel
theorem c465tlrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrr.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078039466) c465tlrl c465tlrr (by decide +kernel) c465tlrl_closed c465tlrr_closed
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009716157) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trll.values = true := by
  decide +kernel
theorem c465trlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trlr.values = true := by
  decide +kernel
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770813818958) c465trll c465trlr (by decide +kernel) c465trll_closed c465trlr_closed
theorem c465trrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrl.values = true := by
  decide +kernel
theorem c465trrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrr.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24040376287) c465trrl c465trrr (by decide +kernel) c465trrl_closed c465trrr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145300609102) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770902686146) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 20504789357
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f3c38cf23038c3f0cf40f100f4ccc00c00cc0cc40f2
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 20504789437
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d00f433d3cf4331f3f0ffcfff00f1
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c0e3c380ce03c8cf2f3f4ffdfff4ff2
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0f38fceff3bc3f
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 20504789457
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d0cc40f100c00fc33f003d
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3f3c380ce03c8cf23038cce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23064789217
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f3338f0e0338c3f33c833d03c80f100c033100f4c0e
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 89589257
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e03c4030033003d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 89589477
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e03c403003f003d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 729589437
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13fcf030fc0f3f3fff0000c3f030fcfc0f03c
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c03833ce0ff3800f203cf4f0fd3fff40cf2
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 729589457
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383f303c8c0e3c3bc3d0cf40f100c0cfc00f7f3d
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 87197257
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c00cc0230380c300f40f1c3c700c00c000c00c703d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 87197357
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100c000cc033031
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330cc0ec0f4c02f00b003
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 87197457
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c30ccc3c00fc0230380c300f40f1c3c703c00c003c30c703d
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 87837457
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0230380f100c003c30c403d
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 87197477
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f0033008c0e030f0f100f703c00c003c03c703d
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 88317577
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3c0cc7c3c00c003c30f033c
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0ce3338c0e0cf40f233c8f0e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 7894717217
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40f133c4ff1ccc30f000c30300cc0031
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033cf0efc3bcce303bc0e3008f02003830e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 10454717217
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d0cf4ff133c43f100f70f000c733000c303003c00f1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033ccce3c3bf0ef338c0ef038f023008302003830e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 20694717217
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f433d3fc4cf10fc403d00c43f0cfc333000c3030c3c00f1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0ff3f38ccef33bfce3c3bc0e0c3800e3008f02303bf0e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 21974717217
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f433d0fc4ff100f403103c733000c3030c3c0cf1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0fffc38ccef33bc0e0c3800e3008f023038f0e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 7896317217
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dffc003103c7f3000c3c300cc3cf0
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c38f0e030c00e3ff4c323cc8c0e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 15576317217
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30ffcc320038c0e03c403d00c3c3000c4cfd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 16856317217
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f100f433df3c3ff000c3c30fcc0031
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccce3f380c3303830e30c8f320038f0e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 20696317217
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf403103c43f1f3c03f000c3c30fcc3ff0
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30ffcf0e3338fce0038c0e3ff4c323cc830e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 21976317217
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d33f40f10fc403df3c3ff000c3c30fcc0031
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccce3f380c3303830e30c8f320038f0e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 2840317217
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc0e030c00f33f403d03f403100c3c3003c4c32
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 4121117217
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200f433d00c80f100c00f00fc03f1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0c3003ccce0fc8c0e3c38fce
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 15640317217
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff00fcc0e030c3fff3f403d33f4c3100c3c3003c7c32
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 470717237
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03d003c4c0f130fc4c00c30c3300f0000c30030c33c00331
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30f3cce0030c30c30c03b300e30cf430c20f30b30ce
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 470717277
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc400f10ccc733313ccc7033130cc7c00c000c0c00c00cc7c331
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030fc0c30c03800c3c030f30c23c30b0002000f7003d0c30bf0c2
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 470717337
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc70cccf3300c00c0c303cc330c
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0e030cfc200f40fd3308c0e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 470717397
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33308c0e300c0f100c300c0cc403d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 470717437
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d33cf00331003c73ff0000c33030ccfc0c03c
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30030c0cc30cf0c3cc2303f4cffd0c308300e
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 470717497
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d000f4c03d00cf40331000c0c03c30cf000f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30c00c30f308300ecc00c30c3
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 470717537
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330380c3330803d0ff4fc20cc70fccff0ff000c0cf0c0f00f1
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 470717577
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc230380f100c303c0cc403d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 470717597
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c0e3c380f100f733c00c303c0cc433d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 470877217
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c0e3c3b03d0cf40f100c033100f733d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1751197217
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d30fc4003d300f40331003c700f0000c30030c33c0c0f1
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f30c3c30c30330c3cc3cc33b3cce0f308300ecc03800c3
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 8151197217
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330803d03f433100c0c303cc00f1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3c33038f0e030f00f
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 14551197217
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c4003d03cf73ff0000c33030ccfc00331
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f0cf0c3fc3300fc00c30c3083cc20c0380cc3
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 20951197217
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff030cfc230383c30ff40f100f4ff000c0cf00cc4cc2
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 472317337
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c03d33c8c0ef03033100c000c30300f1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 472317377
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf230380f100c3c0c0cc403d
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 472317537
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc3ff3ffcfcf0cfc00c03f0f0f3cfc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0e3338fce33c8ff20fc403d0cf4c0e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 472317577
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380c333c8c0e3c380f100f7f3c00c3c3c0cc433d
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 8152637217
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc3803d30f433100c033003c4cf2
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 20952637217
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c3d0cf4f3d03c43f100c03f00cc403d
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 534877217
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380c300f403003c4302
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 8216477217
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc3803d30f40f100c033033c4332
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 21016477217
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403d30f433d33c43f100c03f003c4ff1
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 8216637217
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc38c3d0cc80f100c033000f4cf2
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 21016637217
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833d3cf43320fc403d00c03f003c4c3d
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 536797217
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3030ccc3f00c30e3c3bf033cc8c320cc80f100c003100f4c0e
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 727197257
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd03c70f100f4cccf330c0c00c0c30f033031
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f33008c0ec0cccf3
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 727677257
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc02303b0f300f40f1c3c7c0c00c0c0cc0c703d
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 727837257
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e003cf30023c008c00e0c0c400f1000c0300c300c4003d
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 729277257
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40f1c3c403d3333ccc00c0c0cf033031
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf330c8c0e03cfcf3
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 726717277
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c008c0ec3cf0f100f7c0c00c0c0c03c703d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 727197277
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd00f40f1c3c703d30c4cccf330c0c00c0c30f033c31
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcf03303ccc0ef00b00e00cf0f3
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 727517277
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3c03b002f008c0e00f4c3103c4c0c00c0c3033300fd
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 727837277
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc020038c0e03c403d00c0c0c00c7002
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 729117277
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4f3103c403d3330fcc00c0cf03030c31
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c33b3ce03cf00ef0cbcf2ffc8c0e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 729437277
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce03cccf23fc8c0e03c403d00c0c0c0cc7032
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 727197377
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc33330000c33030cf0c33f30
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf40031003c4f3cc0f030f0cc3f330ffcc
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e0f008000e0c038cffd303f4ccfd30ff43002
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc00f30cfccc3330fc38c033330cccf33
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 727837477
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f008c0e03c403030f003d
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 729437477
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33338fce303bcf2ffc8f0ef0c803d0cf4f3c00c0c3c03c7f32
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 16086557497
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc0f3303bc330ffc03d33f4c3c00c3c3003c7cfd
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 17366557497
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f43f3d3c3f40c3d0f0f000f1000f4333d
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf38f0ce3f338330e3fff4300e0f0383f0e
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0cff0cffcff333c0ccfc333cccc00f3
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 726717577
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc230380ce0cc40f100c303c30f003d
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 726877577
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d0cc40f100f4f3c00c0c3cf0f3f3c
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cccce03ccf0eccf4cc230380ce
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 728317577
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30338cce303833d33c8f0e03c7f3c0cc7c3c00c0c3c3cf003d
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 5912317217
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038033f3f7c3d33f7c32c0f70f100f4c3100c3c3003c4c3d
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033fcf3c3cccf3003f0cf
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 12310557217
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0e0ccc0f300f4c3d00c00f133c4c0e
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 18712317217
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cfdf3f7c3203c403d00c3c30f0c4c3d
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff03ccc3ff0fccff
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 3480317217
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380f3f3f70fd33f4c32c0f70f100f703100c3c3003c40fd
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf303cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 11158717217
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d00f43f13fc4c3d03c70f000c733000c303003c0cf1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0f033c0f3333bcce303fc0e3c3800e0c08f02303bf0e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 11160317217
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff403d00c40f133f7cf03fc3f3000c3c3033c3ff0
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3cf0f0fccc0f333c30e3c3800e0cc8f3230380f3
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 14998557257
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd00f703d33f7ccc00c3c3033300f1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f03cccf3f3cfc3f
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 16280317217
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fcc0e03cc3fff3f403d33f7c3100c3c3003c7c32
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 17560317217
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4fcfd3cff43f3d000f40c3d0ccf4f0fd
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c338330e0fc38300e3f0c8f3323fcc83c0e
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0cff0cffc303f3cf38ffce003cc3c3f
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 1174717257
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f08c0e03c4030033003d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 1174717477
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f08c0e03c403003f003d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 1176317237
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cc33c33cf0c0c330c00c000c30030c0fc3c00c
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4cff1f3fc4c0f13f3300f31003c7c0f1
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03833f20c03bcf3df00f40f3d33cf403f2
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cc0cf30f3cc30f30cf3b33ce003ccf0f3
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xf0fc300), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 1176317257
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf4cf3d000f4c03df00f4fccc03cc4f0cc000c030cc0f33000f1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf33f3cc30f33c3cc0cf300f3833ce00fc833f20c03800f3
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1176317577
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7ffc0cc40f133f3cfc00c3c3cfcf0ffc
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333383ce3f38c0e33c83f23fc8f0e
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172
