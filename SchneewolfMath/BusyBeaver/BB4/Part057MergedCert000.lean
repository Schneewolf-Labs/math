import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def c0M : Machine 4 := unpackMachine4 4558381207
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c70310000c0000c40f1
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003fc0e0008c023038033
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 4590381207
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff133c7cf10fc703103c7c000000c0000c70f1
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf0f40fd00f703d30f70fd
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfecff8c3ef0f8c02000b002c0fb0fe
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf003f00fc0ccc33f0ccc0f
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4545597247
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c0c403dc0f7c0c0000c003030031
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcf3003f0f300cf03303cccf3
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 4545597287
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c0c403dc0f7c0c0000c003030031
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcf3003f0f300cf03303cccf3
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 4932693207
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0200080f1033700230c70c000c43000003000cc00f31
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf3300ccc33003fcc2303bf02cc08f02c308f0e
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 4932701207
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0bc020c0b00203340023008f3130c4331c300000c00330000c40f1
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f3cccc330ccc00f3c3bcc2303b0c2fc080c23308033
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 4932709207
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f00800203c40cdc00803130c73000003000c300f31
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf3300ccc33003fcc2303bf02cc08f02c308f0e
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 4932717207
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf008302c0080cd0008c023cc403130c73000003000c3000f1
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf3330cc333003cc0e3c3b0c23c0bf02f308033
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 4932773207
noncomputable def c8tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331cf0003130c70c00003000cc003c0
noncomputable def c8tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02f008302cc0b00203c40fd0008c02
noncomputable def c8tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c8tll c8tlr
noncomputable def c8trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ecf08fc2ff0bcc2030b0c233083c2
noncomputable def c8trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cc0f0c3cf3300ccc330ccc00f
noncomputable def c8tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c8trl c8trr
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8tll_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tll.values = true := by
  decide +kernel
theorem c8tlr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tlr.values = true := by
  decide +kernel
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c8tll c8tlr (by decide +kernel) c8tll_closed c8tlr_closed
theorem c8trl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trl.values = true := by
  decide +kernel
theorem c8trr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trr.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c8trl c8trr (by decide +kernel) c8trl_closed c8trr_closed
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 4932789207
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0bc020c0b00203f40023008f3100c4c31c300000c003300cf000f1
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0f0ccc03330ccf33303b3c2ff0bcc2fc0b0c20f08f0e
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 4935845207
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0cc00ff038c023038033f3c70f133c7031000003103c4002
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 4939093207
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302000b00230080f1000030000c40cd
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333cccf0e3c0b0c23038033
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 4939173207
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf020308302c008c02cc080f103f403100003c00cc4002
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30cc3333cccc0e3c3b3c233083c23f08033
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 4964701207
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0023008c3e03c400d0003c0000c4c0d
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 4964709207
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 4964717207
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0230f803303c4c0d0003c0000c4002
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 4971093207
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b002300bc0203c40cd000030000c4002
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cc333ccc00f30f8f3efc0b0c2f308033
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 4971173207
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30bf02030b302f0083023c0b00203f40020cc40000f0003103c4c02
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f3cccc330ccc00f3cfbfc230fb3c2f3083c23f08033
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 5825573247
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4300ccc03300c000000300000300c0c0
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f73331000f4c331300c40331c0cc43331
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c18tll c18tlr
noncomputable def c18trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf0033003ccf0c2cc00830c2cc3080033
noncomputable def c18trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3cc30f0cc3c030f0003f000f3003f030f
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trl.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trr.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 5825573447
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331000f40cfc000c4f03100300f0c0000003000cc000303c
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f30003cf00f0c30800330ccf43002fc00bc033
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 5825573467
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0cc030f00c00000c003c030c0
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf703d0cf4f31c0c4331ccc403d
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc033c0cccc2f008f02fc0bcc2
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3f00f03cf0f3003cc0f
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 5828781207
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c3103c70f100c703100030003000c31
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f033003f00f303bc0ec0f4c02f008033
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 5831981207
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033003cc0ec0f4c02f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 5838381207
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c70310000c0000c40f1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003fc0ec0f4c023038033
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 5863981207
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70f133c7cf1c0c7c310000c0000c40f1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff0f8033300bc0230fb033
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 5867181207
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cf1f3c403dc0c40f10000c0000c70f1
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303c033f008c3ef0fb033
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 5870381207
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfe3ffbffe30fbc3e3ff7ffd3008cfe
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cff0cc00fc03f0cf
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 6219093207
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b00230080f1000030000c40cd
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3333ccc033c308c0e3c38c33
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 6244709207
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 6244717207
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c3e00cc0f10003c0000c4c0d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 6244797207
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e00cc00f03c4c3d0003c0000c4c02
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 10964741207
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00800e00cc03d00080310000c0030c4c02
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 10996741207
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x230083313cc403d03000310000c003c00c31
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c00f303c30ff30803e3c0bf023308033
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 10948781207
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00cc00f0038c02f008c0e00f4c3103c4c00000300000c4002
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 10958381207
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4f0f1fc3c4003d000c400f1000003000cc00030f1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf000ccc033f00ccf00e0000830020c03bf00e
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 10945597247
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c00330c00b3002003ccc031000f4300c000003000000c40002
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 10945597267
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d3c3003100f7f00f303c000000c003c00c0c
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30ccf3303ccf02c308302c008c02cc08033
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 10945597287
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f40031000f4c03d0c030f00c000003000cc003f00c
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c3ccf0f3fc3cfc0330c0080033300cc00f3
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 10945597427
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c3c3cf00313c03f000000c00f003cc0
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cc0f3003c3023cf40023008f02
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 11028645207
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e00cc00f0008c02000003130c7c02
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 11031845207
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e00cc00f0008c02000003130c7c02
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 11044693207
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00803e00cc00d00080310000c0030c4c02
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 11044773207
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x230083313cc403d03000310000c003c00c31
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c00f303c30ff30803e3c0bf023308033
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 11044797207
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2300803d30f4f3d00c4c310000c003c00f31
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f033c0f3003cc0ff30803e0c08f02fc08033
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 11060645207
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023cc40023008c3100000c000c4331
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f003cc0f0c3c03efc08cc2f308033
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 11063893207
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cd0008c0230c4f31000030000c40f1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00cc00f303cc3efc0bcc200f8f3e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 11063973207
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f0203f400230083313cc403100003c030c40f1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f00cc00f303c03e30f8fc2330bcc2ff08f3e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 11070253207
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033f00803e03ccc0d0008031000300030c4c02
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 11070333207
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033f00803e03ccc3d00080310003c0030c4c02
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 11332645207
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0ef00800e00cc0f10008031000300030c4c02
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 11335845207
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003f30020c0380033003c40002000000031300c43002
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 11339093207
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008002c0080f1000030000c40cd
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333cccf0e3c0b0c23038033
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 11339173207
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08002c008c020cc40f100003c000c40fd
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333ccc00f3038f0e330b3c23f08033
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 11348645447
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0ef00800e00cc0f10008031000003c30c4c02
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 11364653207
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34c3103c7c0000030003000031
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c033003c03e0008c02f008c3e
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 11364701207
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0023008c3e03c400d0003c0000c4c0d
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 11364709207
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 11364717207
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0230f803303c4c0d0003c0000c4002
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 11364797207
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f130f7cc00003c00fc00031
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003cc3e30083023c08f3e
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 11367845207
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0f803e30f803330080f10008c310000031f0c7c02
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 11371045207
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c03e30f80330008c02000003103c7c02
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 12228781207
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0e300bc0200ccc3103c4c00000300000c403d
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 12238381207
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d0c3c4f0f1fc3c40031000003000cc00000f1
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf000ccc033f00ccf00ef00f430020c03bf00e
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 12270381207
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4fc3d3ccf4003d003c40ff13c0f7fcc0fcc03f0c00f00000000c003f000ff0000031
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccf0cc3cf0cf0003cfc333cccc0c0f000cc3c3e0cff83c0200ff430020c0f8f033
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 12225597267
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d0cf40313030f0c00f7f003303c000000c003c03cc0
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0cccf3303cf0c200cf302c008c023c08c33
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 12225597447
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0f3f008033003fc3100f4c3c0000c0000c4c02
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 12225597467
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0200cc0f300c403d0000c0030f0c02
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 12612645207
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02303803330c40f1000300000c4c02
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 12615893207
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c02cf0083002003c400cdcc0080c31330c40031000000300300c4c331
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303cc30f0003cc00f0303c00330c0cc300eccc0b30c20f0383c33
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 12615973207
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c02cf0083002003c400fdcc008cc3103cc400310000003c0300c4cf31
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f33c3cc00f0f0cc000f3303c00330c0cc300e0cf0b33c20f0380c33
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 12619093207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc333cccf0ec308c0e00cf302c008c0203c40000c000310334f02
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 12619173207
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b002300b3020cc40f100003c000c40fd
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333ccc00f3038f0e330b3c23f08033
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 12628645447
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02303803330c40f1000003c00c4c02
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 12644653207
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc3e300bc0200ccc3103c7c00000300000c4c0d
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 12644701207
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0230f803303c400d0003c0000c4c0d
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 12644709207
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 12644717207
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c3e00cc0f10003c0000c4c0d
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 12644797207
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c333003cf3e3c08c3e00ccf3d03c4c3df300000f003f0000c4c02
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 12647845207
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e00cc00f03c4c020000031f0c7c02
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 12651045207
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f8033003cc02000003103c7c02
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 14868709207
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f0038c02f0080333034c310037c000000c0000c4002
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 14900709207
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x34c0d0cc403130c4f313303f000303c000000c003c03cc0
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fc03e00ccc3f3308f02fc08c023c34002f00bcc2
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 14910309207
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03cc03f00f8c02f0080333034c310037c000000c0000c4002
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 15172709207
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34c3103c7c0000030003000031
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03300fc00e0008c02f008c0e
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 15204709207
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 15214309207
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083020f34fcd00080f10034f000000c0000c4ccd
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300fccf3f3ccff300cfc3330f833e3cfbf33
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 15172717207
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f00cc03ff008c0d3008c0e03c403130c4c000003000f00000d
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 15204717207
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d3008c3e00c40f10000c00f00000d
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 15214317207
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f340f1003430d3300fc00000c003c00031
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcc03f00cfc333c08c3e3cfbf33
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 15297557267
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0230cc03f00c403d0000c003033002
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 14084781367
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4c3103c7c000003000300300c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccce00ffc0230f40fd3008c0e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 14084781567
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc300f00fc03c0000030003003300
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f3103c4031f30303cccf0c31
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3264) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c080fd30f433d3cf4c02
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfcccef308c0e3c3803f
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3264) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 14158381207
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff00300fcc0ec0f4c02f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 14222381207
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff00300fcc0ec0f4c02f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 14478381207
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec00c0f10000c0000c403d
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 14606381207
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec00c0f10000c0000c403d
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 14670381207
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ec00cc0303c403d0000c0000c4c02
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 14798381207
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fcc0ec0f4c02f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 14862381207
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1cc0c400f10c3c4f000000003000cc0000031
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03dfcfc4003d300f733f1fc3c403f10cfc4f3f1
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e3c008300e3c03bc0fdcc0f400fd303f43002
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f300ffc03f0c0ffc0333c33bf0ce300cc003f
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 14926381207
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fcc0ec0f4c02f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 15118381207
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c40f100f4cc00000c003c00fc0
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3cfcf0333c08c0e3c3b333
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 15246381207
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f100f433d3300fc00000c003c00031
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f3c3b0333308fc2303b333
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 14254381207
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc0300fcc3ec0f4c02f0fbcf1c3c4cf1c0c4000300003103c403d
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 14222389207
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4c02c0f70f100f433d0cc4031c0c4f000000c0033000f1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fcf03c30f03f0c0cf0ec00ccc2030b0c2303b303
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 14254389207
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333103c7cc000c70313c03f000000c00f000cc0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf020308f3dfcf4c02f0f433d00f703d30f733d
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0ccfef3fbc033cf80fe330bcc230fb0fe
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3ffc0fcc300ffc3f
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 14337589207
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c03d0000c0000c4c02
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 14862389207
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc4cf100c703130c7f003303c000000c003c03cc0
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c023c08f3dfcf4c02f0f433d00f703d30f733d
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333c338ccef33bc0efc38cc2030b0c2f3080ce
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f00ff03f3ccff33c3ccc3f
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 14894389207
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d30f7c3d00c7c310000c00f000cf1
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33300fcc3f33fbcfe030bc3e03fbc33
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 14983989207
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d0cf733d30f403dc0f7c3df303f003303c000000c003c00031
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f00fc33333cfc3f333bcc203380c23008f02330bcce
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 14987189207
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d00c703100f7f003303c000000c003c03cc0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc23c080c2c3080023008f3d0cf733dfcf4302
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc33300cf03330cf0ce333b30ec03830e033bcce
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33ff3cc03f3ccff3333cf03f
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 14990389207
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7cc000c70313c03f000000c00f000cc0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2fcf4c023c0b33d30f7c3d0cf4f3d
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f338333cccf0ce330bcc20338cce
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cff03f33cfcf300ffc3f
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 14999989207
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d30f433100f7c3df303f003303c000000c003c00031
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ffcfc03f0ccccf3f0fc0ce33380c23008f02330bcce
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 15003189207
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df30003100f4f000000c00f003f00
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38f020308c023cf7f3d0008302
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33333bcce00cff0ef03830e3c380ce
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc03ff0fccf30cccf33fccfcf3
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 15006389207
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d00c403df0f7f003303c000000c003c03cc0
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f33cc03f0cfcccef3380c23008f020338333
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 15015989207
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf300ffcfe03f8cfe0cccc0230f7c3d00c40003003c0000f40c2
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 15019189207
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bc3d300bc0200c403d0000c00f000c3d
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cc03f30ffcfef0f80fe33f8333
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 15022389207
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008c3df0f40310000c00f00003d
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc33303f8cfef3f8cf3
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 15182389207
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf300f0c00f30030c0000003000cc00330c0
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf4033df0cf4003d000c40cf10cfc7c03d
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c117tll c117tlr
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc033ff0cfc003f303ccccf3f00fcfcce3c3380cce3f30800c23c3080cc20cc380333
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 14919997207
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cc03fc3cfc0e03cccf3300803dc0f40310000c00c0c4c0e
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 14926397207
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcf300ff0f3c0cc0f333ccc0ec0f4c02c0c4000300003100f7c0e
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 15175997207
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703dc3f43f10000c0000c403d
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f33fcc0f33008cce3f38cf3
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18311845547
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f300c03f303bcf1300bc0ec3c703103c703c000003c00c4cf1
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 18315045547
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000003c00c7002
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 18625493367
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f0008c0200cc0310037c000000c000030c0d
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 18625493567
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403c00c4cc00003c00fc03cc0
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333ccc0c23c34c023c08c33
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 18644709207
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e30ccc0d0003c0000c4c02
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 18679909207
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403103c400d3c03f000000c00f003cc0
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3300fcf3e00ccc333c0803e0008c020c08c3e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 18683109207
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0c37cc000c400d3c03f000000c00f000cc0
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc330cccf33030803e0008c023c08033
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 18625573247
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003dfccc4003d00cc40031f00c4f33100330f00cfc03000c000000f000f0303c0cc
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ff00fff0f3000fc033fcc0cff0c20c0cf3002cc0f430020c30830f3
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 18625573447
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0230cc0310003c0003f0c3d
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 18631981207
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdf0f40fdc0f4ff1ffc4c3d0fc4cf1f3c40310003c00c0c73f1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fff3bcce3f38c33f03bffd300b3fdf3f43fd3ff4cce
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 18638381207
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33f0ccfce3008ccef33bfce
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff30ffc3fc3ffcff
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 18651181207
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d03c43f100f7f00f303c000000c003c00031
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc03f333803330ccc0e0c38f020008c020038f0e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 18663981207
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f43f10003c0000c4c3d
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffe30ccc020ff4ffdfff4cfe
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 18667181207
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc33f0cc03ff3f8ffef00bc3e33fbffe
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 18670381207
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc03ff0ffcff3ff8c33fff4c0233fbc33
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 18683181207
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf43f100c40f130f7cc03f03f000003c003303fc0
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3300fcc330ff8ffe0cccf3e03f83c23008f0230f8cfe
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 18686381207
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc03f33f8ffe30cfc3f
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 18631989207
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c403d30f4cc00003c00fc03cc0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333ccc0ce3008f020308c33
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 18635189207
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d00c403d30f7f003303c000000c003c03cc0
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc03f00ccc330ccc00e0c38f02300830203080ce
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 18638389207
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce30ccc3d0003c0000c4c02
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 18644789207
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc03f0338c023c08c3330f7cc000c43000003c00fc00f3d
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 18651189207
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf7cc000c403d3c03f000000c00f000cc0
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc330cccf3303080ce30083023c08033
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 18654389207
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403130f4cc00003c00fc03cc0
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333ccc0ce3008f020308c33
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 18663989207
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe30ccc3d0003c0000c4c02
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 18667189207
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8c02f008c3d0003c0000c7c3d
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc3303f8cfef3fbc33
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 18670389207
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cfcfe30cc03f03fbc3d30080310003c0030f4cfe
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 18679989207
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d00c43f130f7cc03f03f000003c003303fc0
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3300fcffe30cc3330f080fe3008f020308cfe
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 18683189207
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7fc000c4c3d3303cc00003c00fc00fc0
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cc3333ccc3c23008f0203080fe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 18625597207
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0fc03f30fc0ff30cfc3d30080310003c0030f7c33
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 18958245267
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33cc03f00cc00e0338c3330080310cc40cc00000c00f30cc2
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 18945469447
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0230ccc0d00000fc00c7002
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 18955045467
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e30cf00200000fc00c4c02
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 18958245547
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f30cc03f333bff1300bccecfc70310fc70fc00000fc00c4ff1
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 19012709207
noncomputable def c154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc73c000c4c3103030c00003000cc003c0
noncomputable def c154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02300bc020c083cd03c40cd3334fcd
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c154tll c154tlr
noncomputable def c154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccf0e00ccc33ff08c0e330bcc23f0830e
noncomputable def c154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcff3fccccf3f3cfff3
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tll.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tlr.values = true := by
  decide +kernel
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154trl.values = true := by
  decide +kernel
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154trr.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 19044709207
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403103c400d3c03f000000c00f003cc0
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3300fcf3e00ccc333c0803e0008c020c08c3e
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 19012717207
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc403130c70c00003000cc033c0
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c08fcd0334ccd0f34c02
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c156tll c156tlr
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cffff3f3ccff300fff330cccf3330cffc23038f0ef0cccf3
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 19044717207
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13037cc00003c00fc00031
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333cccf3e3008f0230f8c33
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 19009533267
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0230cc0fd0000c0c00c7002
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 19108645267
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe30cf0020000c0c00c4c02
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 21764693207
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334c313cc40f1cc030c000030000c00031
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c3803f30ffcc2f008f02fc08c0e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 21764701207
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd30083313cc40f1c3000310003000cc00c31
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33ff308c0e3c0bf023308f0e
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 21828709207
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3008c313cc40f1cc030c000030000c00031
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc00300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 21892709207
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f1033403130c73000003000c300331
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc00300fcc3ff308c0e3c0bf023308f0e
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 21956709207
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x23008f3103c40cdc3000310003000cc00c31
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc00300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 22020709207
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00830203c40cd300803130c73000003000c300f31
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0c300fcc3f3c38003fc0bcc23038303
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 22148709207
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc00300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 22212709207
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc00300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 22276709207
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x23008f3103c40cdc3000310003000cc00c31
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc00300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 22340709207
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc00300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 22468709207
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cd30c4f3103c4f00c300c000003000cc00031
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3c3803300fff02f308302300bc023c08c0e
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 22532709207
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 22596709207
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 22660709207
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33100c4c31f0c40c00003000cc030c0
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02300bc020c08ccdfcc40f10337ccd
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fc3803330cc30e330bcc23038f0e
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffccfcf300ffc3f
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 22788709207
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334c020cc4f3103c70c000c730000030000300c31
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f00cc03f30ffcc2303bf020c08f023308f0e
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 22852709207
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03300fcc3ff308c0e0c08f02fc08f0e
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 22916709207
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008f3103c40cdc3000310003000cc00c31
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0330ccc03ff308c0e3c0bf020308f0e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 22980709207
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103373c000c73000003000c300c31
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03cc3f300fcc0e3c3bcc23c0bf02ff08033
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 21828717207
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334c020cc4f3103c70c000c730000030000300c31
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc30300fcc3ff308c0e3c0bf023308f0e
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 21892717207
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff008c0e0c0c0f10334031000300030c4c02
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 21956717207
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0ef0080c20c0c0f10334031000300030c4c02
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 22020717207
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc303f008c0e030c0f10334031000300030c4c02
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 22148717207
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0c03f30fcc0e3c0bf02f308f0e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 22212717207
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0c03f30fcc0e3c0bf02f308f0e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 22276717207
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x23008f3103c40cdc3000310003000cc00c31
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30300fcc3f3038f0e3c0bf02f308003
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 22340717207
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30300fcc3f3038f0e3c0bf02f308003
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 22468717207
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd0c34f3100c4c3103c4f00c300c000003000cc00cc0
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f00cc33300ffcc23038f02300bc02fc08f0e
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 22532717207
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc023337ccd33c7f3103c40cdf0c403130c73000003000c300f31
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03f30fc33ffc3bc0e3c3bcc23c0bf023038333
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 22596717207
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008f3103c40cdc3000310003000cc00c31
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f3038f0efc08cc2f308333
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 22660717207
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0203c40cd333403130c73000003000c300f31
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc33333ccc0efc0bcc23c3803f
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 22788717207
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334c020cc4f3103c70c000c730000030000300c31
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc33300fcc3ff308c0e3c0bf023308f0e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 22852717207
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0ccc03f30fcc0e3c0bf02f308f0e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 22916717207
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008f3103c40cdc3000310003000cc00c31
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33300fcc3ff308c0e3c0bf020308f0e
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 22980717207
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103373c000c73000003000c300c31
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0f30fcc03f3038f0efc0bcc2ff08333
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part057

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def c194M : Machine 4 := unpackMachine4 21764773207
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd3008f3130c433103c43c0cf033000003000c300031
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3c3803f30fcfc2ff08cc23c0bf02f308c0e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 21764781367
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f3038c02f008cce0fc4c3103c700c000300000c40fd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 21764781567
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd30c4f3103c703cccf33000003000c300031
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f333803f30ffcc2303bf02f008f023308f0e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 21828789207
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4c023cc4c310cc40f1cf030c00f0330000030000300031
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fcf0e0c0cc3fff083c23f08cc23c0bf02f308c0e
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 21956789207
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f30380c20f0830330080f103f4031000300030c7c02
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 22148789207
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd3008c313cc40f1c3033c00003000cc00031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0c0c03f0f0bfc23c0bf02f308c0e
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 22212789207
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd3008c313cc40f1c3033c00003000cc00031
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0c0c03f0f0bfc23c0bf02f308c0e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 22276789207
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c023cc40f103f73c000c73000003000c300c31
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f000c30300fffc2303bcc23c0bf020f08f0e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 22340789207
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0030c0c03fff08c0efc0bcc20f08f0e
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 22468789207
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d03f4f3100c4c3103c4cc0cf033000003000c300fc0
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3333038f0e00ffcc20f0bf02f008f02030bfc2
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 22596789207
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c023c080fd3cc40f1300b3c000c73000003000c300c31
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0ccc03f30fffc230383c2330bcc23f08f0e
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 22788789207
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0203c43313cc40fd00c70c0cf0330000030000300c31
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f3c3833330fcfc2ff0bcc2fc08cc20f08c0e
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 22852789207
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd3008c313cc40f1c3033c00003000cc00031
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0ccc03f0f0bfc23c0bf02f308c0e
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 22916789207
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0ccc03f0f0bfc2fc080c2f308c0e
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
noncomputable def c208M : Machine 4 := unpackMachine4 22980789207
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03cc3f300fcc0e3c383c2fc0bcc2ff08333
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 21892797207
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff008c0e0f0c0f103f4031000300030c4c02
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 22148797207
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f403130c4f31cc030c000030000c033c0
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e0f0c03ff30bfc2f008f02fc08c0e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 22212797207
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f0080f10cc4f3103f73c000c73000003000c300c31
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0f0c03f30fffc2303bcc2fc08cc23f08f0e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 22276797207
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c023cc40f103f73c000c73000003000c300c31
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f000c3c300fffc2303bf020c08f02f308f0e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 22340797207
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc3030f0c03f3038f0efc0bcc2ff08003
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 22660797207
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0fcfc02303803f0ff40f103f4031000300030c4c02
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 22788797207
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd3008f3130c433103c43c0cf033000003000c300031
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f3c383f330fcfc2ff08cc23c0bf02f308c0e
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 22916797207
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cc40f103f73c000c73000003000c300c31
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0ccc3f300fffc2303bcc2fc080c20f08f0e
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 22980797207
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff008c0e0fcc0f103f4031000300030c4c02
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 21767845207
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3008c0ef03b0f133c7031000003103c7cf1
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21835093207
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c023cc40f103370c000c43000003000cc00c31
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f300cf0300ffcc2303bf02cc08f02c308f0e
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 21835173207
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc08c02f0080fd3cc40f1c008c31cf00031c300000c0033000f00331
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33f3c0cf0e300c03fff0b3c23f08cc2fc0b0c2f308c0e
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 21899045207
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff00c03ff038c023038c03f3c70f133c7031000003103c7002
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 22155045227
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000000c00c7002
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 22155045247
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000000c00c7002
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 22155045267
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303800303c4002000000c00c7002
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 22155045287
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000cc0303c7002000000c00c4c02
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 22155045327
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000000c00c7002
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 22155045347
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000000c00c7002
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 22155045367
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303800303c4002000000c00c7002
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 22155045387
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000cc0303c7002000000c00c4c02
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22155045467
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000003c00c7002
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 22155045487
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000003c00c7002
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 22155045527
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c7002300803100000c000f0331
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0300fcf0ec308cc23038c03
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 22155045547
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f1000003c00c7002
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 22155045567
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3033c0cf0ec308c0e300cf02300b30203c400000f0031c0080c2
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 22155045587
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf03030cf0ec308c0e300f302c008c0200c40000c0003c03c4f02
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 22219053207
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c00d000003103c7002
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 22219093207
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c00d000003103c7002
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 22219133207
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc023038c0303c403d0000c0000c7002
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 22219173207
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330200f7002300833100000c000c40f1
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0300fcf0ec308cc23038c03
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 22283045207
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc00e3038003000b002000003103c4c02
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 22347045207
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300f002000003103c4c02
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 22603093207
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c02f00b30203c40cd000030000c7002
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3ccc03f30fcf0ec30bcc23038c33
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 22603173207
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02c30b302300bc023c080f103f403100003c00cc7002
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3ccc03f30fcc0e3c38fc2f30b3c2ff08c33
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 22795045227
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc023038c3300c40f1000000c0333002
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 22795045267
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c008c020c0833103c40cc00000c000c4002
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f30cc3333ccc30e3c3800ec308cc23038033
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 22795045287
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e30cc0f100000cc00c7002
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 22795045327
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccf333038f02c308f0e30080f1c0080cc000030000c7302
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 22795045347
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b002300833100000cc00c40f1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3300fcf0ec308cc23038c33
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 22795045367
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b002300830200c433100000c003300f1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf3300fcf0ec308cc23038033
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 22795045387
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c7002300803100000c00330331
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cccf3300fcf0ec308cc23038c33
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 22795045467
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e30cc0f100000fc00c7002
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 22795045527
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b002300b30200c433100003c003f00f1
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf3300fcc0e330b3c23f08f0e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 22795045567
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02c30b002300b30200c433100000c003f00f1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3333ccc03f3038f0e0f0b3c23f08c33
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 22795045587
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b002300b30200c433100003c003f00f1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf330fcc03f3038f0e330b3c23f08c33
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 22859093207
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccf333038f02c308f0e30080cdc008031000030003c7302
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 22859173207
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b002300b3020cc40f100003c000c40fd
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30ccf3300fcc0e330b3c23f08f0e
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 22923045207
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308302cc08f02000b002000003103c4c02
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc330cccf333c380ce0038c0e0c38033
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 22987045207
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce7000052a839c00014a8002a9ad826000a001a098002814d826000ad6b609800035a9281000a0000c2800000c92810000000040000000022810000a6a4a04058000051a
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5829ad736739cd6b5cda0e729ad73601600535cd9ce729ad7362c1ca6b5cd9ce7014d736839c0535cd8b07000a736739c0029cda0e7000a73601600029cd8b07014d736
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757793293610) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20e7014d6bb2c1c0535aec058000a6bb839c0029aecb07000a6bb739c0535aec00029ad4970000d6b525c00000064972c1cd6b5cd805835ad7360000053525dce7000a6bb
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa6b5b0c002b5ad6c30160d6b5aec002800a6c3000a0535b0dce735ad6bb839cd6b5aecb0729ad6bb739ca6b5aee0e729ad6bb0160a6b5aecb0735ad6bb
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23623685819) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261088130870) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ad6a9ad029a00280030000), (unpackWindows 6 3 5 0x58160e839ce7380028000), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757793293610) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23623685819) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261088130870) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 21838245207
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffc0e3008c0ec00f0f133c7031000003103c7cf1
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 21902245207
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffc0e3008c0ec00f0f133c7031000003103c7cf1
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 22158253207
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec00c0f10000c0000c400d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 22158269207
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fcc02303800303c400d0000c0000c4002
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 22158293207
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec00c0f10000c0000c400d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 22158309207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fcc02303800303c400d0000c0000c4002
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 22158317207
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000f00303c400d0000c0000c4c02
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 22158333207
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec00c0f10000c0000c403d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 22158373207
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cc40f100f40c00000c003c00031
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff0033308c0e3c3b303
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 22158389207
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff303c30f0033038f0e0c0cf0200f4c0200c40003000f0003c40c2
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 22158397207
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f0033038f0ecc0cc0203c403d3c00000300030000c4f02
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 22222293207
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080cd300bc0230c4f31000030000c40f1
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fc30c03f30ff003f308c0e3c3b303
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 22222373207
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02330bc0203f4c023c083313cc403100003c030c40f1
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fcf0c03f30ff003cc0cc0e3f0bfc23c3b0c3
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 22286245207
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303b00303c400000c4c02
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 22350245207
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc02000003103c4c0e
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 22478253207
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fcc0ec034c02f03bcf1c3c4cf1c0c4000300003103c400d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 22478293207
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033000fcc00d0c008300e000c400f1000003000cc000000d
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 22478309207
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c008300e300cc00f1000033000000c4c00d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 22478317207
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0c008300e300cc00f130034f000000033000000c4300d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 22478381207
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fcc0ec0f4c02f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 22542293207
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5b00cda45016d4436914000369251500000434a04000290d2812da2da49ea4b68800028100000008a0400299b495800000000400000524a100000a86d25600004942281
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16d492a28cb68b6886bf00000021a5c0004948697016c000228ed1799b444ab45e86d11280028008b36000a0001028002d24a40a000b2522cd8b688006697
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3097342509826) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x86d0cda3692a21a03369253688929000200030000), (unpackWindows 4 3 5 0x16c5b440028000), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3097342509826) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 22606245207
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffc0e3008c0ec0cf0f133c7031000003103c7cf1
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 22798253207
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300833103c430d0f00fc000000c03300031
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f3c3b0333308fc2303b333
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 22798269207
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0203080f10c34c023f0003100000c03300331
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff333c3cf3f33c3b0330f08fc23038333
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 22798293207
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3cf3f3c0ccc0e3c3b33330080f10c34fc00000cc000c4f02
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 22798309207
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c080f10c340023f0003100000c03300331
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f00cf0333f08c0e3c3b333
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 22798317207
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f10c34c023f0003100000c03300331
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f00cf0333f08c0e3c3b333
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 22798333207
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0ec0cc0f10000cc000c433d
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 22798373207
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f10cf4c023f0003100000c03300331
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc3cf3f300ff0333f08c0e3c3b333
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 22798389207
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0203080f10cf4c023f0003100000c03300331
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03fc0cc3333f08c0e3c3b333
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 22798397207
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f10cf4c023f000310000cc00f00331
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03fc0cf3333f08c0e3c380f3
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 22926245207
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcfcc03fccccf0ec0cf0f33f08f0233080f100000313008c0e
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 21780669447
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff00800e30380f10334031000003c30c4c02
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 21908645487
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4c3c000003cc0f3c3c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0300ffc0ef3c4c023038c03
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 22548645567
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080f133c4c3c000030000f0031
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0cccf0e0308c0ef03bf0e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 22555093207
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cd0008c0230c4f31000030000c40f1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00cc03f30fcc0efc0bcc20038f0e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 22555173207
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f0203f400230083313cc403100003c030c40f1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f00cc03f30fc00e3038fc2330bcc2ff08f0e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 22820677207
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0d03c40310cc4c0d3f03cc00f03f000003c003303fc0
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3f303cf0f3cfccf3ec0ccfc23c08cc230fb333
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 22948677207
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f13034f0df303fc00003c00fc00031
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f3cfb0333308fc230fb333
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21796701207
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c0230f80f10003c0000c400d
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 21860709207
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 21924709207
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 21988709207
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 22052709207
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 22180709207
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 22244709207
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 22308709207
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 22372709207
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 22500709207
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 22564709207
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c340cd0034f3103c4c0d00c7f00f303c000000c003c00c31
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc03330f8f3e00fff02f308302300bc023c0803e
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 22628709207
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 22692709207
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d30340310000c00f0000f1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33f0cfc3e300803e30f8033
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 22820709207
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10037cc000c43313c03f000000c00f0000c0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3e3cf80333c08cc23c34002300803e
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 22884709207
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc03e0008c0230f80f10037c000000c0000c4c0d
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 22948709207
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303403103c400d3c03f000000c00f003cc0
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3e00cc333030803e0008c023c08c3e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 23012709207
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc3f330f8c0200f803330340f10037c000000c0000c4002
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 21796717207
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0230f80f10003c0000c4c0d
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 23012757207
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc0230fbc3303c4c3d0003c0000c43fd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 21796773267
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f1f3000cc00c7f000303c000000c003c00cc0
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f30f833e3cf8f023308f3d30f433d300803e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 21796773287
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f4c0230f80310003c0003300f1
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 21796773487
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f40fc00c4331f3003c00003c00fc03fc0
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcf3e00fcc3f3308fc203f4c023c08c3e
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 21796789247
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0300310003c003033031
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccfef3f803ff0f80fef0f4c0230fb0fe
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 21796789327
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe00fcc3d3008c3e30300310003c0000300f1
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 21796789387
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230f80fe00c40f10003c003030c3d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 21796789427
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230f80fe00c40f10003c0030f0c3d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 21796789447
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4f03dfc0f400f13c0c7f0310c0f7f0fc0c3f0f0fc3c0f000003c000303cfc0f00031
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f000fcf03f3cff803fe0cffbf3fe3c3f800fe0c3fbf002fc3f430020c0fbf0fe
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 21796789527
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3e3cf80fe3c08cc230f4f3d3008fc2
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 21796789567
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230f80fe00c40f10003c0030f0c3d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 21796797227
noncomputable def c327tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17770008a34751c86ce8d2ebb8000820751c00228d0b770008a34016e0002081cbb8000820000000004028ea0000820bba800020828bb8000820
noncomputable def c327tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5ddc0000d017770213a34751c0000d00b7700003405ddd36ce8d1d470213a345ddc86ce8d1d474db3a342ddd36ce8d0b770213a34
noncomputable def c327tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787893402164) c327tllll c327tlllr
noncomputable def c327tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28bbb66d74cbaeed9b5d32eea366d74c016ed9b5d31cbbb66d74ca2ee0435d32ebb810d74cbba80435d3005b810d74c72ee0435d328ea366d74c
noncomputable def c327tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa2ee0041d32eea001074c016e0041d31cbb801074ca2ef09b5d32ebbc26d74cbba909b5d3005bc26d74c72ef09b5d328ea001074c
noncomputable def c327tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811662620492) c327tllrl c327tllrr
noncomputable def c327tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811594069836) c327tlll c327tllr
noncomputable def c327tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ebb80065b9a3a804356e405b80065b972ee00196e68bb80065b9000109b4a068ea00065b900000008a04000010d2810000d9b4a06eea00065b9
noncomputable def c327tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaeed9b56e405bb66d5b972eed9b56e68bbb66d5b9baee04356e68ea366d5b9016e04356e5cbb810d5b9a2ee04356e6eea366d5b9
noncomputable def c327tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3223910929849) c327tlrll c327tlrlr
noncomputable def c327tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ddcd9b5744b77010d5d15ddc0435745d47366d5d1a2ef09b56e6ebbc26d5b9bba909b56e405bc26d5b972ef09b56e5d47010d5d1
noncomputable def c327tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x75160436774002810d9dda3960436776ee5810d9dd751c0041744b7700105d1751d09b5744b77426d5d15ddd09b574577700105d1
noncomputable def c327tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612548855249) c327tlrrl c327tlrrr
noncomputable def c327tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811662620089) c327tlrl c327tlrr
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211427645260) c327tll c327tlr
noncomputable def c327trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ee5c26d9dd751709b6775775b66d9dd000b09b67768e5c26d9ddbb96d9b6775d45b66d9dd5dd60436774002b66d9dda396d9b6774b75b66d9dd
noncomputable def c327trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2dd6000106977580109dd000a0001029d45800041abb960042775d4580109dd5dd709b677400280109dda3960042774b7580109dd
noncomputable def c327trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787525065181) c327trlll c327trllr
noncomputable def c327trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x751686ceed8002a1b3bb6a39686ceedaee5a1b3bb675160022ed8b758008bb6000a0022eda8e58008bb6bb960022ed97758008bb6
noncomputable def c327trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb96084eed9775cdb3bb6000a084eeda8e58213bb6bb9736ceed9d45cdb3bb65dd686ceed8002cdb3bb6a39736ceed8b75cdb3bb6
noncomputable def c327trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787490749366) c327trlrl c327trlrr
noncomputable def c327trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089132058) c327trll c327trlr
noncomputable def c327trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7700086af5ddc0021abc0004db36970000084da5dd4700086afbb96000110800000086972dd6084eed97758213bb6a396000110800021b3697
noncomputable def c327trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbba886cdabcb7721b36af5ddc86cdabe8ea21b36afa2ee0021abeebb80086afbba80021abc05b80086af72ee0021abdd4721b36af
noncomputable def c327trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811593000623) c327trrll c327trrlr
noncomputable def c327trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72ef36cdabe8ea4db36afbba936cdabc05bcdb36af751d36cdabcb774db36af72ee86cdabe8bba1b36afbaee86cdabd7774db36af
noncomputable def c327trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaee084dabc05b82136af72ee084dabe8bb82136af5ddc084dabe8ea02136afbaef36cdabdd4702136af2ddc084dabeeea02136af
noncomputable def c327trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2799192192687) c327trrrl c327trrrr
noncomputable def c327trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24597182127) c327trrl c327trrr
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011523267510) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787456514525) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2139b6686cc008426d6cda04340040000), (unpackWindows 16 3 5 0xbaef45ddcbb80b7bba9475177716ee751cbbacb75ba8bbb97472c0028000), c327t⟩
theorem c327tllll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tllll.values = true := by
  decide +kernel
theorem c327tlllr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlllr.values = true := by
  decide +kernel
theorem c327tlll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787893402164) c327tllll c327tlllr (by decide +kernel) c327tllll_closed c327tlllr_closed
theorem c327tllrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tllrl.values = true := by
  decide +kernel
theorem c327tllrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tllrr.values = true := by
  decide +kernel
theorem c327tllr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811662620492) c327tllrl c327tllrr (by decide +kernel) c327tllrl_closed c327tllrr_closed
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811594069836) c327tlll c327tllr (by decide +kernel) c327tlll_closed c327tllr_closed
theorem c327tlrll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrll.values = true := by
  decide +kernel
theorem c327tlrlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrlr.values = true := by
  decide +kernel
theorem c327tlrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3223910929849) c327tlrll c327tlrlr (by decide +kernel) c327tlrll_closed c327tlrlr_closed
theorem c327tlrrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrrl.values = true := by
  decide +kernel
theorem c327tlrrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrrr.values = true := by
  decide +kernel
theorem c327tlrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612548855249) c327tlrrl c327tlrrr (by decide +kernel) c327tlrrl_closed c327tlrrr_closed
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811662620089) c327tlrl c327tlrr (by decide +kernel) c327tlrl_closed c327tlrr_closed
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211427645260) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trlll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trlll.values = true := by
  decide +kernel
theorem c327trllr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trllr.values = true := by
  decide +kernel
theorem c327trll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787525065181) c327trlll c327trllr (by decide +kernel) c327trlll_closed c327trllr_closed
theorem c327trlrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trlrl.values = true := by
  decide +kernel
theorem c327trlrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trlrr.values = true := by
  decide +kernel
theorem c327trlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787490749366) c327trlrl c327trlrr (by decide +kernel) c327trlrl_closed c327trlrr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089132058) c327trll c327trlr (by decide +kernel) c327trll_closed c327trlr_closed
theorem c327trrll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrll.values = true := by
  decide +kernel
theorem c327trrlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrlr.values = true := by
  decide +kernel
theorem c327trrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811593000623) c327trrll c327trrlr (by decide +kernel) c327trrll_closed c327trrlr_closed
theorem c327trrrl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrrl.values = true := by
  decide +kernel
theorem c327trrrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrrr.values = true := by
  decide +kernel
theorem c327trrr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2799192192687) c327trrrl c327trrrr (by decide +kernel) c327trrrl_closed c327trrrr_closed
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24597182127) c327trrl c327trrr (by decide +kernel) c327trrl_closed c327trrr_closed
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011523267510) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787456514525) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 21796797327
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff30f8c3d3008cfe03c7c0c00c400c0003c0030303f1
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 21796797347
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff3008c3e33f80f10fc7c0c0003c0000c4c3d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 21796797367
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff3008c3e33f80f10fc7c0c0003c0000c4c3d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21796797467
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22810000032ca04059800e6c40166e8a5b126d9ba296c49b660039b126d980c96c4016698a5b126d9800071800000000400059800071801660325b126d9a6296c4
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb36800e8cd6cda003a335b36ba298cd000ae8a6334b36ba298cd000a003a334002a6298cd2cda98a6334b3680c98cd0000e8aca0400280c98cd6cda0326335b36a6298cd
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40022657) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x281d19ae2cda0000ce800299319ae6cda074669800280069ae000b14c66b8b36c5319a66cdb14c6698b3699319a62cda001a699b3680069a66cda64c6698b3681d19a6
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16607452de6d981d14b79b6664c52dc059c5314b79b6714c52dc05980064b79b6600192dc00045315970000001965c00019315970000074565c05999314b7
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870055605050) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089418) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1d18a6264c40073a294c5203240030000), (unpackWindows 6 3 5 0x26d980b36cda59b40028000), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40022657) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870055605050) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089418) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 21796797527
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x331fff00310ff0cfcf3f0ffcf0f03c0ff03f000003c00f303f3c
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc0ff3ff8f3e33f803f3f08f023308f3d0fc4c3d3008c3e
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 21796797547
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c40f10fc7cfc0003c00f0f3ffc
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fccfe3ff4c0230f8ffe
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 21796797567
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff3008c3e33f80f10fc7c3c0003c0000c4c3d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 21799853367
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c0fc3002fc008303e3c0c400f100000c00c000c430cd
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 21799853567
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15734a05715800089900000008a057193aaeab4bc64eabaad0000010d281bc646abaad00591aaeab45c646abaad17190006ab4000000004000590006ab4bc64001aad00593aaeab4
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb57365762b88000302016f57562e5715d5d58b9bc5757562e400280cd95dbc5603562e4b78d5cd92d5c5603562e4b7880cd92d016e00022862b880cd92d8ae357364b405b80d58b9
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235586771097) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ae26ab9758b789aae5d68ae2001975a2b8d5d574a2de35755d28b7880065d62de20355d2800280d574a8ae20355d280029aaebb6000a00010280028008bb6000aeabaed8002d5d574a
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f15baae6c7016eeab9b1c05b9aae6c75c566ab9b1ef159aae6c75c56eab9b1d71580066c7bc560019b1c0001aae6972de2eab975800000086970000eab9a5c05b80066c7
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386050082262) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788260717314) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1575406abaae355c00200030000), (unpackWindows 7 3 5 0x2dcb78c571bc56b8ac0028000), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235586771097) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386050082262) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788260717314) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 21799909207
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334f0f1fc3c430cdfc0c400f10000000313c0c430f1
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fcf33efccf8003ffc0f8033efc008303e3c0f8333e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 21799917207
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59ae0b6c101660001e8405980cb6c19b66032db040002e0b2810000000040000000022810000042ca066d98000799
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6cde0000c09b36ae0b84d2cde0000c08002ae0b84d000a032e134b3680cb84d6cda032e134b36ae0b84d
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669773108929) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b36c1709ae6cda65c26b8002c1709ae2cdb05c26b800299709ae2cda001a6b9b3680069ae000a00226b8b3699709ae
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b6600196fe6d9c1705b7016600196fe6d999705b7000065c165c0004170597016665c16dc059c1705b7
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34199) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089674) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x105c0cb82e0b019600200030000), (unpackWindows 6 3 5 0x26d980b36cda59b40028000), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669773108929) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34199) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089674) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 21799989207
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c0fff0020c0f803fe003c430fd0000000313c0c43002
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 22183997207
noncomputable def c340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf10fc7ff1f0c7f31000030000c40f1
noncomputable def c340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f020ff4ffd03f4cfdf3f7ffd
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c340tll c340tlr
noncomputable def c340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcfe3ffbffe3cfbf3eff08c3ef0f8cfe
noncomputable def c340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f30ffc3f3cfccff
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tll.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tlr.values = true := by
  decide +kernel
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trl.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trr.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part057

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def c341M : Machine 4 := unpackMachine4 22823997207
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0f40f1f3c43f1f0c433100003c000c7f31
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308c02f008f020ff4ffd03f4cfdf3f7ffd
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcccfef3f8ffef0f8f3e3f0bfc230fbf3e
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3f30ffc3f0cfccff
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 21803093207
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3f30fbf02f308f3ef0080cd3008031000030003c4f02
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 22187109207
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fcf3ef308c3e000cf02f008302033400000c40f1300bf02
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 22827109207
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c02f0083020cc40f100000c000c40cd
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcf3e330bcc230f8033
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 22187117207
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3f3cfbcc230f83033c08c02f0080f100000310337f02
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 22827117207
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020334c02f00833100000c000c40f1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcf3e330bcc230f8333
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 21803173207
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f020cc40f100003c000c40fd
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcc3ef308fc2ff08f3e
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 22187189207
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c080fd000003103c4c02
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fcf3e0f0bfc230f8303
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 22827189207
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308c02f008f020cc40f100000c000c40fd
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f30f8f3e0f08fc2ff08333
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 22187197207
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08c02f0080f1000030000c40fd
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fcf3ef30bfc230f83c3
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 22827197207
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f020cc40f100003c000c40fd
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f30f8f3ef308fc2ff083f3
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 21870301207
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00830cd0f33400f13f0c4f33100c34f031f33000031f0c000000f0003cc00f03000c31
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfc0c3f3f0fc003f3f00cf3033c0fc3c3eff308303efcc083c02ff0083302fc308f003
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 21870381207
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f7c3103c4031000300030c43f1
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc03f30ffc3f33f8ffe300bc0230fbc03
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 21870397207
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3002fc00830fd0cff43ffd3c0c400f100003c000000c40ff1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff000fcf03f0cff83ffe3c00cf0ff
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 21934245207
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffc3e3008c3ef00f0f133c7031000003103c7cf1
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 22190245247
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff00c03f30fbcf1300bc3ec3c703103c7c0c0000c0c00c4cf1
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 22190245267
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0300fc0033008c3e300c0f10008c0c000000c00c7002
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 22190245327
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c3ef00c031000000c30300f1
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 22190245367
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0300fc00300f8c3e300c0f10008c0c000000c00c4c02
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 22190245387
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ef00c0f10000c0c00c4c02
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 22190245527
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0833103c4c023cf00fc00003c030f0031
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff30ffc300ffc033f08c3e3cfbf03
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 22382293207
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3ffc0cf3ef00fcc33c080cd3008031000030003c4c3e
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 22382373207
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc20cc40f100003c000c40fd
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cffcc33cfbc03fc0ffc3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 22510301207
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3300ffc0d3008c3e03c400d0003c0000c4c0d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 22510309207
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3300ffc3e00f8c3e30ccc0df0340310003c0003c4c02
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 22510317207
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc0d3c0340c0d003c7f0c0000c4000dfcc03fc000cc03f0000000030000f00030c0
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f000fc303f00ccc0c333f0ccf333000cc303e0f0f830023cc3400cd0f008f033
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 22510381207
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfd03c43f10003c0000c4c3d
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc03ff0ffcff33f8ffefff4c0230fbc33
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 22510389207
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd00ff4033d003c4f03d03cf433c00ff0030c000003f0000f3000031
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cff03ccc003f3c0fc03fe3c0cc303e033080fc20c3f80333
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 22830245227
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc3300fcc3ef3c4c02f0fb0f1c0c40f1f330000c030ccc00c4cf1
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 22830245327
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfff3f0ccc3e3cfbf33300803103c4ccc000030c3f30f02
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 22830245367
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc203c4c020c08fcc00c4ccc00000c00f30331
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ff3ccff3ffcfc33fcccf3e30f833e00cccf3
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 22830245387
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffcc03ffcccf3ef0cfcf33c080f13008fcc0000ccc00c4c3e
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 22830245527
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0833103c4c020ff0ffc00003c033f0031
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff300ffc333f08c3e3cfbf33
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 23022293207
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc03f33ffcf3f0cff33ffccc3e3008f0203c40000c000310f34f3e
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23022373207
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc20cc40f100003c000c43fd
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff00fc33f33ffcf33cfbc33fccfff3
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 22580645387
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f3cf8c3ef0fbf3e30080f133c4ccc00000cc00c4f02
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 21812709427
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4f3c03f00310303cc00003c00fc00c3c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf803f3c08cc23034f0d300803e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 21812717427
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d3008c3e03f00310003c0030f00f1
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 21812789427
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3e3cf80fe3c08cc230f4f3d3008fc2
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 22580645567
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008f0203c4cf13fc4ffc00c40fc00003c033f0331
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0ffbffe0cccf3efcf8c3e0f08fc2f0fbcfe
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 22587045207
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8c020f08cf1000003103c4ff1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffe0ccc3fe03f8cfef3f8ffe
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 23172645247
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03380c230383033008c3103c400c000300000c7c02
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 23172645287
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0c0c03f03380c230380033008c3103c400c000300000c7c02
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 23172645327
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03380c230383033008c3103c400c000300000c7c02
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 23172645447
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03380c230383033008c3103c403c000300000c7c02
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 23172645527
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1300833100c4c313cc70c000f33000003000030033c
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f033830330ffcc230380c23c0bf023308f0e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 23175845207
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308c023c080c2ccc40f10000031c0c70f1
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3033038f0e0c0cf03
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 23182245207
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030830020030b00c2003c700f1000000031c00c4c0f1
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f0cc0f3303000ff0303cc038c00300c0cc303
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 23188645287
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000c30303c4c02000000c00c40c2
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 23188645447
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f1300bc0200c4c31000030000f0f31
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0c03f30fcf0e030bcc230380ce
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 23188645487
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0203080f1c3c4c0200c7031000003cc0f3331
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcf0300ff03f300c3033308c0e3c3b303
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 23204661207
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34c0203c70f13034031c0c7f000003c00f303331
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f3c0c03fc0fcf3e0c0ccc2030b0c230fb303
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 23204669207
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300b3023c370f13037002ccc4031c0c7f000003c00f3000f1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0cf03c0fcf3e300ccc2030b0c230f8303
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 23204677207
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf023c34c0230370f1003430d0cc4031c0c7f000003c00f3000f1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33fc30cf03030c03f0c0c003c00cc3ec308cc23cfb303
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 23204701207
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30300fcc020308c3e03c400d0003c0000c4c0d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 23204709207
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f000c30300f8c020308c3e30340f10037c000000c0000c4002
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23204717207
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c230f830303c4c0d0003c0000c4c02
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 23204733207
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c230f830303c4c3d0003c0000c4c02
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 23207853207
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c4c0df034c31000300000c7c31
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0c0c03f30fccfe0308c3e03fbcfe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 23207933207
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f7c3d300bc310003c0000c40f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffcfe30f80fe33f8303
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 23214245207
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f000ffc03f3c00c303e033f80303003083002cc00bc031000000031003c4f0c2
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 23758261207
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330dc0c34c30d3003700f1303c4030dc00c4f0c0000c430c0000033000cc30000f1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003f0cccf033330ccf3333300cc300ecc03b00c20c00800c2303080333
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 23780661207
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0d30340f1c3c430dc0c7cc000c7f000003c003303331
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fccccf33c0fcc3e3cfb0c23c080c23308333
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 23790261207
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002003c4f00d00c34003100003f0000c303c031
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00ccc003ff00fc0cfe00308f0c20c0f8f033
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23745477267
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3303cc03030f000000c00f003f00
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b30d3c34c0dc0c400dc03430d
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cf0c2cc08f020308cc2
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cff0f3ccccf3303cc03f
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 23745477287
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02cc34f0dc037031003430d3c33cc03030f000000c003300031
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fc0f3c3cf03fcccf0330ccccc2030b0c200ccf33
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 23745477487
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303ccc303f0c00c0f3f000000003000cc00030c0
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c34030dc0c37c00dc00c4000dc0034f00d
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cf0033f00cfc0c20c00800c2c03080033
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ffc0f3000fc00f3c0ccfc3333cccf00f3
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 23758341207
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc008f0023ccf7c03d00cf7f33d0c3c40031cc0c430c0000033000fc303f0f1
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fc003f3cccff333c00ffc0cef00cff00ef0308f00e003380333
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 23790341207
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3df0f433d00c7c310003c003300cf1
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33300fcc3f33fbcfe030bc3e03fbc33
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 23745557267
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc33333ccc3330080c2f0cc33d30f7c3df030000f000cc000c7002
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 23745557287
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d3c0f40031f00f4303dfc00030c00000330003c000f00c
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff03300ccc30f3f00cf303300cf4300200308f033
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 23745557327
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc03f30080c20ccfc0c00c400c0000cc0303033d
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 23745557487
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc03ff0ccc020308333f0f403130f4cc00003c00f0f033d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 23745557527
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3cfcf03c00000cc03f00cfc
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc33333ccff30308cc20cf4c023c08fc2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 23745597267
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf40313030f0c30f7cc03f03f000003c003303fc0
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fcf3330cc33303cf0c20f08f02300b302030b3c2
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 23745597287
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d00cf4330c000c4c03dcc030f00c0000330000c303f00c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3000ff30f33c3cff0f300cccc0f300308c033f00cc30f3
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 23745597427
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc030f0f3c3303cc00003c00fc00fc0
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33303cc03f3c080c20cf4f3d30083c2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 23812645247
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c430ccc30031c30000c0003000cc0300c
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020308c02f008f0203c4cf10cc4f31fcc7cf1
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0ccc0cec338ccef038f0e330bcc2303bf0e
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f3ccff3300ffc3f
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 23812645287
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c430f1c00c430313c0c4c00cf0030000c00003c000c00300031
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00efc03b00c23030bc0c23c00bf0023c3c7f0f10c00800c2
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0ccff0ce000cf00330c33b30cec0338c0cef0338f0ce
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0ff003f0c0ff303f3cccff333f0ccc3333ccccc003f
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 23812645447
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c433cccf0031c30003c0003000cc0303c
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bc023c0bf0233c7cf1f0c4f31fcc4c02
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccccef338333fc380ce330bcc2f03b0ce
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ffccc03fc0ffc3f
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 23812645487
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0fc0333000ff30ce3c03830cecc0cff0020c3c43002000c40000f0000c03c3c0c400c2
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 23815853207
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10cc7331c3c403100003000303031
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23c080c2c30b30d003700d0c34c02
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c338ccef33bf0e303bc0e3c380ce
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03f3ccff3300fc33f
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 23815893207
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x18534c08002800050a8ea20000c0800b19b4c35002ce6d30d4000014d3024c7400022a4004814d89900138536264000000228100000000400000369895800014c48a0531d36988a9
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1266d1b1c004b9b46c74c740019b1c000000a69700014c29a5d31d368e6c7026347369aa3a8b9b4762026203369a8002b69854a0262002b4d8098d30ad368ea266d1d8800029a6483
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57203494) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6d30e6d0cda368ea39b85340a680cda61400280030000), (unpackWindows 4 3 5 0x4c7404c40048000), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57203494) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 23815933207
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c7331c3c4cc00000c003c00031
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23c080c2c30b33d00f703d0cf4c02
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c338ccef33bf0e303bc0e3c380ce
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03f3ccff3300fc33f
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 23815973207
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd45c0336345d1d00cd8d1002c66d32d531d00008a94c74da662a400b51b4cb500120536265d1d0000899d4740002264000000228100000000400000369995800014cc8a04004e54d899
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98d32ad368ba266d34da3a88006d360000da36c9a2e88006d360262002b4d8000014d30200019534c0b51d368d8d1d45cda36345d1d368d8d18ea20000c08002800050a
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3649917737169) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa69920c000000a6978ba2da369aa3a880cda6a0262da369aa3a8b68da6a026203369aa3a899b47668ea346d1d9a3a8b68da3a8ba346d34da3a8d1b4d36000ada6552a2e880cda6a
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d1d51b46c7d47546d1b1f51751b46c7d47466d1b1c004d1b46c74c7546d1b1f51719b46c74c7466d1b1f51d00066c74c740019b1dd1d00066c7001266d1b1dd1d19b46c7
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87205527) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2450440015158) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xda668da19b46d1b95340a680cda65400280030000), (unpackWindows 9 3 5 0x6a3a747498ea3a8c5d10263a8b80048000), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3649917737169) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87205527) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2450440015158) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 23822245207
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c038f0020030bc0c20c3c7f0f1000000031cc0c43002
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc003fc00fc303f00cccf3330033bc0cef00cff333
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 23828645227
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c3133c730000030000c00c0c
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033833300ffc0e3c0bf02030bf0e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 23828645247
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020030830f10f3c43002000c4c03100000300c0f030c331
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc0333000fcc03fcf308f00ecc3080cc20f308f30e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 23828645267
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313c33f0c00c7c0c0000300303030c
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0b3023c08c0233c7cf1c00bc02
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccccef33bf0ec30bcc2f0380ce
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03f0cccf33fcccc3f
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 23828645327
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2f03833300c4cf1000000c3030c02
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 23828645367
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00ef03833333c4c020000c0c00c40c2
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 23828645387
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030bc0e0ccccf10000c0c00c4c02
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 23828645447
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0233c7c31fcc7cf1fcf033c3cf0c3c0000300f0f0031
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fc33300ffc3f333bf0e033bcc2fc080c2f03bcce
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 23828645467
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc33300fff0e030bc0e0338f02300bc0200c40000c00c3c33c7f02
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 23828645527
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300833133c4ff13cf00fc00003c030f0031
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffce0ccc03ff03bf0e0308cc23f0bcce
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 23828645567
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33300fff0e030bc0e0338cf13008c3c000030000c4f02
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 23828645587
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08ff130080310000c3c3cf0cf1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33300ffcce0f0bc0efc3bfce
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 23844701207
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f30080c2f0f800d30340310003c0033c7c0d
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 23844733207
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33300fcc02030bc3e33c4c3d0003c0000c7c3d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 23847853207
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c4c0df034c31000300000c7c31
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccc03f30fccfe030bc3e03fbcfe
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 23847933207
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f7c3d300bc310003c0000c4cf1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffcfef0f80fe33f8333
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 23854245207
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc3333fbcfe0ccfc3ef0080c233c400000c7c3130080fe
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 23860645227
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c4300230cc40031300c430f10c330c00c30c3300c0000030000c33003ccc
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f3ccf80333300fc3cc2cf30b30c20030830c203308f03e
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 23860645287
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f0ccfc3efcf803f0308c023c080310000ccc33c4cc2
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 23860645327
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f030bc3efcf8cf13008ccc000030c00c4f02
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 23860645367
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33300fc33e330bc3efcf8f0233c4c0200c40000300ccc0cc40c2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 23860645387
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ff0fbf3e0cccc023c080310000ccc33c40c2
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 23860645467
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030bc3e0ccccf10000cfc00c4c02
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 23860645487
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e3308fc23c08ff130080c20cc4ffc00c4cfc00003c00ff0cf1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc33ffcffcff00ffffe0ccc3fe33fbcfe3ffbc3f
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 23860645527
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300833133c4ff10ff0ffc00003c033f0031
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffe0ccc03ff0fbf3e0308cc23f0bcfe
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 23860645567
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08cf13fc4c023ff003100003c033f0331
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffe0ccc03ffcfbcfe3308fc2f0f83fe
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 23860645587
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ccc03ff3f83c2f0fbffe3008cf13fc4ffc0000cfc00c40c2
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 23940645247
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c430ccc30031c30000c0003000cc0300c
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308f02fc080c203c4c020cc4f31fcc7c02
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcce0ccf333033b0cef308c0e3c38cce
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f33cfcf300ffc3f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 23940645447
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c433cccf0031c30003c0003000cc0303c
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308f02fc080c233c4c02f0c4f31fcc7c02
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcce0ccf333033b0cef30bc0efc38cce
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f33cfcf300ffc3f
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 23943853207
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34331ccc403100003000303031
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30b0c23308f020c3730d30080c2
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c455tll c455tlr
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3f00ff03f0cfccf33ccff330ccf0ce333bccecccfcf3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 23943893207
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3f333833333cf00d30080310000c0000340c2
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 23943933207
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30b0c23308f02ccf4c02030b03dc0c403d33000003000f0000c433d
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3f00ff03f0cfccf33ccff330ccf0ce333bccecccfcf3
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 23943973207
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0f433dccf403100000c03300331
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00ffc3f0cfc3330308cc23338cf3
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 23956645227
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f0cfccf3333833300fc0c23008f0200c4000030030c0cc4cc2
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 23956645247
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff0fc3333038cce33cc0f1300830c000000c00c40c2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 23956645267
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333cc03f30080c2000030c00c4cce
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 23956645287
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f02030803100003000c30c02
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03f0ccc0f333ccc3f
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 23956645327
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0ccccf300fcf020308031000030c3008cce
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 23956645347
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0ccccf300fcf020308031000030c3008cce
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 23956645367
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38c0e3c0800230080c2fc3030c3c30c0c000000cf030031
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcffcf3fccccf300ffc330ccc033333bcce30ccf33
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 23956645387
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bcce3c080c2033bf0c00c430c00003003c30c02
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3f3ccff3330cfc330ccccf3
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 23956645447
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf02300bc0233c7c31fcc7cf1fcf033c3cf0c3c0000300f0f0031
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fccf300ffc3ff3380ce333bc0e030bcc2fc38333
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 23956645467
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfff3f00fc33333cfc3f3308f020308031000033c3008cce
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23956645487
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333cc03f30080c2000033c00c4cce
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 23956645527
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f0cfccf3333833300fc0c23008f0200c4000030033c0cc4cc2
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 23956645547
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc03ff0fc3333c38cce33cc0c23008f0200c400000f033c03c4c0e
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 23956645567
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0ccccf300fcf020308031000033c3008cce
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 23956645587
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f02030803100003000cf0c02
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03f0ccc0f333ccc3f
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 23959893207
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0ccccf300fcf02030830d00000313008cce
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 23959973207
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f0cfccf3333833300fc0c23008f020cc400003000310cf4cc2
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 23972645267
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc3f0cccc33f0cccf333f8c0203080310003c0cc00bcfe
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 23972645327
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3f33f833333cc0313008c0c000000cf0300c2
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 23972645447
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc33333fbcfe33cc0c2300bc0200c400030f3c3cf0c40fe
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 23972645467
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f0ccccfef3f8cf30308c02f00bc3c0000c3c00c40fe
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 23972645527
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc023c080313ff3ffc0cc4cfcf3f3c3c00003c0fcf03fc
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc33f00ffc3ffcfc33333cccfe3308fc23ff8ff3
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 23975853207
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023037c0d3008c31000300000c7c31
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc33303f8cfef3f8cf3
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 23975933207
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff0fc33333fbcfe33cfc3d30080310003c0030f40c2
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 23988645227
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3f33f833333cc03130080cc000000c0f300c2
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 23988645267
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc203f8f020308cc200c433100003c00f30c02
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3f33ccff30ff8ffe0ccc03f
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 23988645287
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83c233f8c0200003cc00c40c2
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f33ccff300fc0ff
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 23988645327
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f02030803100003000f30c02
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc03f0ccccf33fcfc3f
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 23988645347
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80c23308fc20cc4c0200003cc00c4f02
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fc03f0ccccf33fcfc3f
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 23988645367
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310f30fccff30ccc00000c00333ccc
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e3f0833e3cf80c230083023c08cc2
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccc033f3f8ffefff8c33
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fc03ff3ccff3ffcfc3f
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 23988645387
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff00fccf33fcfc3f3ff80c233f803100003cc3008333
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 23988645467
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333cc03f30080c200003fc00c4cfe
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 23988645487
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83fe0308cc23f0833130083fc00003c000c4f02
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff00ffc3f0ccccf33fcc33f
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 23988645527
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08f020308cc200c433100003c00ff0c02
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff3fcc03f3ff833333cfc3f
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 23988645547
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3fcc33333cc03f33f8c02030803100003fc0fc4ffe
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 23988645567
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3fcc33333cc03f33f80c20f0803100003fc3008ffe
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 23988645587
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83fe0308cc23f0833130083fc00003c000c4f02
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fc03ff0fc3f30ccccf33fcc33f
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 23991893207
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f0203083cd000030000c4c02
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc03f0ccccf33fcfc3f
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 23991973207
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08f020308cc20cc43fd00003c000c4c02
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff3fcc03f3ff833333cfc3f
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 24132645227
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c020cc403130c4f3100300c0c3003000003000cc0030c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f033833330ffcc230380c23c0bf023308f0e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 24132645247
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008f3130c433103c400c0c333000003000c300031
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0ccc03f30fcc0e3c38cc2fc080c2f3080ce
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 24132645267
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f0080f130c4f31000800c0c333000003000c300031
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f00cc33300fcc0e3c380c23c0bf02f3080ce
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part057

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def c501M : Machine 4 := unpackMachine4 24132645287
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400044c92816e1c002b511cdc000ad44001ca8ab5100e7000ad44739c002b5130dc000010000000000401cdc0000100017005464630e7000ad44
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x544c08002800050a6e1c0055ba5cdc00156e9001ca8d5ba40e700156e9739c0055ba5b868002be1739a000af870e68002be1000aa8caf870e700156e9
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61874383841) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x739a000315b0e68000c566e1c0545cd9cdc0151736016e05455280e70151736739c0545cd8002aa26c26c36e00014280004551716001c0545cdb0e70151736
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e1a002a37c002aa2a8df039a002a37dce6800a8dfc39a002a37f0ed0000aab6e340002aac000000a897039a05471580002a2648373b40002aac0ed0151aab
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1891530443862) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983066932490) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x151545400295130000), (unpackWindows 12 3 5 0x7370dc3b0e739ce039c0039b86e1cd739a07340028000), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61874383841) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1891530443862) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983066932490) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 24132645327
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1300803130c4f31c30000c0003000cc0030c
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0ce0ccc03ff308c0e3c0bf020308f0e
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 24132645347
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1300803130c4f31c30000c0003000cc0030c
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0ce0ccc03ff308c0e3c0bf020308f0e
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 24132645367
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c0230c4f3103c400c0c333000003000c300031
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f00cc33300fcc0e3c380c23c0bf02f3080ce
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 24132645387
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230c4f3103c400c0c333000003000c300031
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0330ccc03f3038f0efc080c2f3080ce
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 24132645447
noncomputable def c506tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a076e60006dc476dc002b7100072a2adc46318001b711cc60006dc40000000040005c0151918dd7800024a00e60006dc4
noncomputable def c506tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00014299ba800030276ea0000c08000015130203b60546aa4002aa32be163360002a65ccd8000a99dbb60002aa5dba8012bf1
noncomputable def c506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72127105) c506tll c506tlr
noncomputable def c506trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdb9803459b98c600d166e731803459b80e600d166e016e05455280ed8151756000aa89b099dba800ae46dd6e000152b6ed8151756
noncomputable def c506trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aa2a8df03b6001a35f6ed80068d776ea002a37d8cd80068d776dc03459b80002a264830000002a25dccd80068d7
noncomputable def c506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879905902) c506trl c506trr
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72685334) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa8aa2a0014a8980030000), (unpackWindows 13 3 5 0x6ddb03b6e66d8cdbb7576dc003b6e601cc7318c6300028000), c506t⟩
theorem c506tll_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tll.values = true := by
  decide +kernel
theorem c506tlr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tlr.values = true := by
  decide +kernel
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72127105) c506tll c506tlr (by decide +kernel) c506tll_closed c506tlr_closed
theorem c506trl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506trl.values = true := by
  decide +kernel
theorem c506trr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506trr.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879905902) c506trl c506trr (by decide +kernel) c506trl_closed c506trr_closed
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72685334) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 24132645467
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230c4f3103c403c0cf33000003000c300031
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0ccc03f30fcc0e3c38cc2fc080c2f3080ce
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 24132645527
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1300833100c4c313cc70c000f33000003000030033c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f033833330ffcc230380c23c0bf023308f0e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 24132645547
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1300803130c4f31c30003c0003000cc0033c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0ce0ccc03ff308c0e3c0bf020308f0e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 24132645567
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1300803130c4f31c30003c0003000cc0033c
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0ce0ccc03ff308c0e3c0bf020308f0e
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 24135845207
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2cc3083002cc00800c2303c40cf1000000031300c4ccf1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc003f300fc033f0cc3b330e0f30b3cc2cc0380333
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 24139093207
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b00230080f1000030000c40cd
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333cccf0e030b0c23038c33
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 24139173207
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02030b002300b3020cc40f100003c000c40fd
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3333ccc03f3038f0e330b3c23f08c33
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 24142245207
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e3308f02030bcc2ffc7cf13fc40f1000003133c4c02
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfc03fc0ff33fcccf0330cccccefc380cef33b0f3
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 24148645447
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f1300bc0200c4c31000030000f0f31
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0ccc03f30fcf0e030bcc230380ce
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 24164661207
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc343002cc034ccf10c034330d303c40031300c4f0c000000f0003f3000cf1
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f000ff333e00cccc03fcc0f83cc2cf30b30c20030830c203308333e
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 24164669207
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x23c340cd30340f1003430df303f003303c000000c003c00031
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0cccf3300cc33e3cf8c3300f80c2c30b30230083023c08c3e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 24164701207
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3e0ccc0c23008f0230f8c0d03c400df300000f003f0000c4f0d
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 24164709207
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303403103c400d3c03f000000c00f003cc0
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3e00cc333030803e0008c023c08c3e
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 24164717207
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf83330308c023c08c3e303403103c7f000003c00f300f0d
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 24164733207
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf83330308c023c08c3e30f403103c7f000003c00f300f3d
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 24164797207
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c40f130f7cc00003c00fc03fc0
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33300fcc3e3c080c20f08f3e
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 24167853207
noncomputable def c523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c70c00003000cc00031
noncomputable def c523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bf0d300bc0d03c7cf13034f0d
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c523tll c523tlr
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfc03ff3f833330fc0fe3cfbf3e30fbf02030bcc2f0f8cfe
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tll.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tlr.values = true := by
  decide +kernel
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 24167933207
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08c02f008f3d30f7c3dfcf40f1f0c7f31f300000f003f0000c7cf1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00ffcfe0cccc3f03f8f3efcf8c3e030bcc2f0f8cfe
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 24171045207
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fc0fe30f8f3e0ccc0c23c0bf02300800000c40f1f00bcc2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 24385541427
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3100c4c313ff3cfc0ff3ffc03f0c3cf0f3c000000c0000f0cfc
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0c30f0cc0230f7c3df008c3f
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 24385589427
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33100f033c00c40c00000c003c00cc0
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0c0c300fc0c20cf4c023c08cc2
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 24385453447
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc02030c03f303403130c403c000300003f0c02
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 24385461447
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b03130c4c0d03f30fc000003cc0f0031
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ffcf0cfc3c30ccc30f0c03f
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 24385469447
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f30fc0c3f008c030f0f00230c4c0d03f0000c00003c00c4c02
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 24385477447
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b03130c4c0d03f30fc000003cc0f0031
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03fc0fcc3f0f0f3c3030f0c3330cfc3
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 24385493447
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130340fc000003c00c4c02
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 24385501447
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc02030c03f3034c3100340fc000003c00c4c02
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 24385517447
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130340fc000003c00c4c02
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 24385533447
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc02030c03f30f403130c403c0003c0003f0c02
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 24385541447
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfd30f7c3df3f403130c40fc000003c0ff3c31
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3f0080c300fc0ff
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 24385549447
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130f40fc000003c00c4c02
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 24385557447
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c02f0c4c3d33f43fc00c403c000300003f0c31
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3f00c0c300fc0ff
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 24385573447
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130f40fc000003c00c4c02
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 24385597447
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130f40fc000003c00c4c02
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 24391845547
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc300ff0c3303bc0e030ccc3
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 24449541207
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff403d30f4c310000031f0c7c3d
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3f0080c300fc0ff
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 24449557207
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f030f0c3330f03d300b031000003100f4c03
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 24548773207
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc40c00000c003c00cc0
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc03e3008f02330833e
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 24551853207
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0c0fe030c03ff008c0d3008031000300030c403e
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 24551933207
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0c0fe030c03ff008c3d30080310003c0030c403e
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 25025445247
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc3cccf3f3cf031300bc0c0000c0c00c40f3
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 25025461267
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c0c4c0df037c0c0003c003030031
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f330cfc3303cccf3
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 25025493267
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30cc0f33008002c0080330034c0c00c7c000000c000030c0d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 25025501267
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300ff0023008c3300c400d0003c003030c0d
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 25025517267
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230cc0f300c4c0d0003c003033002
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 25025461287
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcf300ff0f3c0cc0f333cf00dc0c400df0300003000c0c00c4c02
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 25025509287
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c008c033003cc00310000330000c030c00d
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 25025541287
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c0000c003030ccc
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0230c403dc0f7c02
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03fc0fcff3f3cc3f3cfcfff3
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 25025589287
noncomputable def c555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c0c330330cccc30f30ccc030f00c0000330000c033f00c
noncomputable def c555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff33f3cc0ff30ffccff33033ccfc3303ccc3f330f3cc
noncomputable def c555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c555tlll c555tllr
noncomputable def c555tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0c2300cfc0330c30b30c2300f7c03d0c008f0c2
noncomputable def c555tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3ccccf3f33cc3cf33c3cff0f3f03cc30f3cc3cc0cf3
noncomputable def c555tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c555tlrl c555tlrr
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c555tll c555tlr
noncomputable def c555trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff30ffcf3ff3ccfccf3f3ff3cc03f30cfcff3f3
noncomputable def c555trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ff333f3ccfff33f30cffc33f300ffc03f00cfc333f
noncomputable def c555trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c555trll c555trlr
noncomputable def c555trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffffcff00ffcc3ff0f3ff3cff033fcccfff33fcfcff
noncomputable def c555trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc3fffcfffcffff03ffccfffccffcf3fffcfffcfff
noncomputable def c555trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c555trrl c555trrr
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c555t⟩
theorem c555tlll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlll.values = true := by
  decide +kernel
theorem c555tllr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tllr.values = true := by
  decide +kernel
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c555tlll c555tllr (by decide +kernel) c555tlll_closed c555tllr_closed
theorem c555tlrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrl.values = true := by
  decide +kernel
theorem c555tlrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrr.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c555tlrl c555tlrr (by decide +kernel) c555tlrl_closed c555tlrr_closed
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trll.values = true := by
  decide +kernel
theorem c555trlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trlr.values = true := by
  decide +kernel
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c555trll c555trlr (by decide +kernel) c555trll_closed c555trlr_closed
theorem c555trrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrl.values = true := by
  decide +kernel
theorem c555trrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrr.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c555trrl c555trrr (by decide +kernel) c555trrl_closed c555trrr_closed
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 25025461427
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cc03fc3ccc0203cccf33034031c0c4c3c0003c00f0f3c0d
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 25025541427
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff0031f0c4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0080f300fc0ff
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 25025453447
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f33fc30f3c3c0003000c0f30fc
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdf0c4c0d00c703130c7c0d
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f33fcfff333cfcf3f0080f3c3cc3f3
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 25025461447
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ffc00c703133f3cfc0000c3cf0f0ffc
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020f373cdff370cdc037c0d0337ccd
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03ff3cc3f303cf0f333cf3f3
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 25025477447
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4ffcfff0031f0f0cfc0000c0030f3cfc
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc0200cfccd003700df037fcd
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3c3cccf3f3cf3f3
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 25025501447
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00bf0023c3340c0d0cc34fccd3f0c400313c0c43c3c00000303c0cff0f331
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff00ffcf33f3c0fcfc3f0c3fc00f303fcff0c2ff00bf302ff308003f
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 25025517447
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310cff000313c0c430fc00000303c0f0f03cfc
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0083002fc008f0cd3c034fc0d3cc34fccd
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f03fcc003f0c0fc00f3fcc0bf0c2ff30803f3
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0cff0f3fc00ff3f0fc333f3ccfc30ff
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15423) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15423) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 25025533447
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3df3f7c31fff003130f4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3300bc020fcfc3f
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 25025541447
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bc3df3f7ffd3ff00310000c3c33f3c31
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 25025557447
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c0230f7c3df3f4ffc00c4c3c0003c0033f3c31
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0cc0f300fc0ff
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 25025573447
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c02f0c7c3df3f4ffcfff0cfc0000c3cf3f0031
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 25025597447
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bc3df3f7ffd3ff00310000c3c33f3c31
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 25025461487
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcf300ff0f3f0cc0f333cfc0dc0c4c0df0f0000f000c3c00c4c02
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 25025541487
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bc3130f7c3d33f0ffc0003c0030f0031
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 25025541547
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f40fdf3f4031f0c4cfc0000c3c3ff0c3d
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3300bc020fcfc3f
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 25089453247
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c43cccf30031c0300cc000300000330cc
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cdf0c400d3034ccd
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f33fcfff333cfcf3f0080f3c3cc3f3
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 25089453267
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc008f002fc33430cd3c3370002cc0c400310c0c4c00c00000c000f0030300d
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03ff303f000fc303f003ff33f33cfcc03f3f00cc00f30cfcff3f3
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 25089453287
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c70cc0003000c0333cc
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300bc0200ccfcdf034ccdf337fcd
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fffcc03fc0ff3f333cfcf30fccff3
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 25089453367
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0fcfc0203cc03f3334c31303700c000300000c4c02
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 25089453447
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c70fc0003000c0f33fc
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc02f008fcdf034ccdf337fcd
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fffcc03fc0ff3f333cfcf30fccff3
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 25089453487
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c70fc0003000c0f33fc
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300bc0230ccfcdf034ccdf337fcd
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fffcc03fc0ff3f333cfcf30fccff3
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 25089453567
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd30c4f31303703cccf33000003000c300031
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff00fcc3f0cffcc203cff02f008f0233083f3
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 25089461207
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc3cccf3f3cfc0d300b031000003130340f3
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 25108669207
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0d0c0340c0d3ccc4fc310ccc4000d3c0c400310c0c43c000000030000cc003c31
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc08c3023f008cc020f00bfc02fc00830023c00800020f33433cd300080c02
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc3c33000ccc0ce3333830333303bfcc23003bf0c2fcc08f0c23f308c30e
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc03ff0c3fcf33f003fc0cff3f0fcf03f0f0fc003f00fcc0ff30c0fc333f
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 25089477207
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cfc02ff34c02c0cfccdf034ccd30c400000c70313034fcd
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3fffcc3f3cfccff300fc0ff
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 25089493287
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f03cfc0200cc3f33334c31303430c000000c00c4c02
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 25089493367
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x23008c0d3c34ccd00c4c31000000c0c30f31
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03f30fcf3f00cc0f33c0bf02f3083f3
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 25089493387
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c0d3c34ccd00c4c31000000c0c30f31
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03f30fcf3f00cc0f33c0bf02f3083f3
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 25089493487
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000003c30f033c
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bfcd300bccd3037c0d3334fcd
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c584tll c584tlr
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f3fcfff3f3cfc3303cccf30fccc3f
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 25124709207
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd000830d0034c0d3c3403130c4f000000c003300f31
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc03f03cc3f330fc03e0cfbf02f008f02f308033
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 25089541207
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bcfd3ff7ffd30f7c3d0000031f0c4cfd
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 25089557207
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc02f00bc3330f4cfd0000031f0c4ffd
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 25089573367
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cf4cfd3ff4c313cc43cc00000cc00c4c3d
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f300fcc3fff080333c0bf02f3080f3
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 25156645247
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002c00c43031cc0c7c00c00000c000300300031
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cff0ce003cf30ce0c03b300e0c338f0ce
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcc33f3ccfccc3f3f03cc03f3c0fcfc3f3
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303ff303f000ff003f0c0fc00ff
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 25156645447
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338f0ce0c008f0020c03800310c0c4c03c00000c000f00f33031
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ff0c0ff303f003fcf3f3fcfcc33f3003cc03f3ccfcc003f
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 25159845207
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc3cccf3f3ccc0ef03b031000003130080f3
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 25188661207
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cc03fc3cfc3e03cccf33008c0df0340310003c00c0c4c3e
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 25188677207
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcf300ff0f3c0cc0f333ccc3ef034c02c0c4000f0000313037c3e
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 25188701207
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c3e03cc00d0003c0000c4c0d
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 25188709207
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc3e300803e00cc00d3037c000000c0000c4002
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 25188717207
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c0000c4c02
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 25412645247
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc4f3f130fc7c3f10cfc7003100fc7c00c00000c00c000c703f1
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc00ff00f3303cfc0f33c33bf0ce0c00830cecc33800f3
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part057

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def c598M : Machine 4 := unpackMachine4 25412645267
noncomputable def c598tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a010db342ce80436cd2d3a0008b34a5b00022cd316c0008b3401680022cd0b3a0008b340000000040296c0000720c5b00001c8273a0008b34
noncomputable def c598tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a35adb342ce8d6b6cd2d3a21adb34a5b086b6cd316c21adb34016886b6cd0b3a21adb34b4e80436cd296c010db34c5b00436cd273a21adb34
noncomputable def c598tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695629953844) c598tllll c598tlllr
noncomputable def c598tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a1ab9d1016686ae74400000022810000869ca0400035a72812ce80001d0273a0000740b4e8d6b6cd296c35adb34c5b0d6b6cd2d3a0000740
noncomputable def c598tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2969b5ab9d1c5a6d6ae744b39b5ab9d19ce6d6ae746d39b5ab9d1c5a686ae744002b5ab9d19ce686ae746d39a1ab9d1a5a686ae744059b5ab9d1
noncomputable def c598tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771384588753) c598tllrl c598tllrr
noncomputable def c598tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695685135156) c598tlll c598tllr
noncomputable def c598tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d39800e9d1a5a6003a744059800e9d12ce6003a746739800e9d1b4e6082e746969820b9d10166082e744b39820b9d19ce6082e747169820b9d1
noncomputable def c598tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb4b000e9e19d2c003a784b4b020b9e19d2c082e786d8b020b9e12d2cd6ae78674b35ab9e12d2c86ae78674b21ab9e1b62c86ae786d8b35ab9e1
noncomputable def c598tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395574360529) c598tlrll c598tlrlr
noncomputable def c598tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2739810da2eb4e604368bad8b0000822016604368b8b39810da2e000ad6b6878b4b0000822000a0001028002810da1e000a86b687a74b0000822
noncomputable def c598tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ce6d6b68bb169a1ada2e0166d6b68b8b39b5ada2e9ce686b68bad39a1ada2ec5a604368b8059a1ada2e2ce686b68ba969a1ada2e
noncomputable def c598tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2845819591214) c598tlrrl c598tlrrr
noncomputable def c598tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3129689041377) c598tlrl c598tlrr
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 673233361) c598tll c598tlr
noncomputable def c598trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x274b0008c36b62c00230da9698010a2ec5a600428b8b4b0008c362ce600428ba7398010a2ea5a6d6b68bb169b5ada2e016600428bad398010a2e
noncomputable def c598trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2739800043ab4e600010ea74b35adc36b62cd6b70d8b39800043a9d2c86b70dad8b21adc369d2c04370dad8b010dc362d2c86b70d8b4b35adc36
noncomputable def c598trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 776048008246) c598trlll c598trllr
noncomputable def c598trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d3980086cfa5a60021b3c05980086cf2ce60021b3e73980086cf00000021a5c00021ad697c5a600010e8000010d3830000d6b4e0c00035ad697
noncomputable def c598trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc5a60435b3e739810d6cfb4e60435b3e969810d6cf000a0435b3c059810d6cf2d2c0021b3e74b00086cfb62c0021b3cb39810d6cf
noncomputable def c598trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395574335183) c598trlrl c598trlrr
noncomputable def c598trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2845818487866) c598trll c598trlr
noncomputable def c598trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb4b21ad6cf9d2c86b5b3ed39a1ad6cfa5a686b5b3f169a1ad6cf016686b5b3cb39a1ad6cf9d2c0435b3ed8b010d6cf000a86b5b3e739a1ad6cf
noncomputable def c598trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d8b35ad6cf0168043576f169b5ad6cf2d2cd6b5b3e74b35ad6cf9ce6d6b5b3ed39b5ad6cf000ad6b5b3c059b5ad6cf2ce6d6b5b3e969b5ad6cf
noncomputable def c598trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3129724294863) c598trrll c598trrlr
noncomputable def c598trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x316c21ad5db0168d6b576e73a21ad5dbb4e886b576e96c21ad5dbc5b0043576c05a21ad5db9ce8043576ed3a010d5dba5b0043576cb3a21ad5db
noncomputable def c598trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc5b0004176e73a00105dbb4e8004176e96c00105dbc5b0d6b576c05a00105db9ce8d6b576ed3a35ad5dba5b0d6b576cb3a00105db
noncomputable def c598trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771539785179) c598trrrl c598trrrr
noncomputable def c598trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771484603867) c598trrl c598trrr
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 776048006863) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3107867777582) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x835ad435a04340040000), (unpackWindows 17 3 5 0x62d8a5b16c5a74b1696b4e939d0b3a00b4c5a74b4ed39ce732ce602cc0028000), c598t⟩
theorem c598tllll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tllll.values = true := by
  decide +kernel
theorem c598tlllr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlllr.values = true := by
  decide +kernel
theorem c598tlll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695629953844) c598tllll c598tlllr (by decide +kernel) c598tllll_closed c598tlllr_closed
theorem c598tllrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tllrl.values = true := by
  decide +kernel
theorem c598tllrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tllrr.values = true := by
  decide +kernel
theorem c598tllr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771384588753) c598tllrl c598tllrr (by decide +kernel) c598tllrl_closed c598tllrr_closed
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695685135156) c598tlll c598tllr (by decide +kernel) c598tlll_closed c598tllr_closed
theorem c598tlrll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrll.values = true := by
  decide +kernel
theorem c598tlrlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrlr.values = true := by
  decide +kernel
theorem c598tlrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395574360529) c598tlrll c598tlrlr (by decide +kernel) c598tlrll_closed c598tlrlr_closed
theorem c598tlrrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrrl.values = true := by
  decide +kernel
theorem c598tlrrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrrr.values = true := by
  decide +kernel
theorem c598tlrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2845819591214) c598tlrrl c598tlrrr (by decide +kernel) c598tlrrl_closed c598tlrrr_closed
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3129689041377) c598tlrl c598tlrr (by decide +kernel) c598tlrl_closed c598tlrr_closed
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 673233361) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trlll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trlll.values = true := by
  decide +kernel
theorem c598trllr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trllr.values = true := by
  decide +kernel
theorem c598trll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 776048008246) c598trlll c598trllr (by decide +kernel) c598trlll_closed c598trllr_closed
theorem c598trlrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trlrl.values = true := by
  decide +kernel
theorem c598trlrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trlrr.values = true := by
  decide +kernel
theorem c598trlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395574335183) c598trlrl c598trlrr (by decide +kernel) c598trlrl_closed c598trlrr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2845818487866) c598trll c598trlr (by decide +kernel) c598trll_closed c598trlr_closed
theorem c598trrll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrll.values = true := by
  decide +kernel
theorem c598trrlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrlr.values = true := by
  decide +kernel
theorem c598trrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3129724294863) c598trrll c598trrlr (by decide +kernel) c598trrll_closed c598trrlr_closed
theorem c598trrrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrrl.values = true := by
  decide +kernel
theorem c598trrrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrrr.values = true := by
  decide +kernel
theorem c598trrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771539785179) c598trrrl c598trrrr (by decide +kernel) c598trrrl_closed c598trrrr_closed
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771484603867) c598trrl c598trrr (by decide +kernel) c598trrl_closed c598trrr_closed
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 776048006863) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3107867777582) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 25412645347
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008c313cc43f1c3333cc000300ccc30031
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f300fcc3f3338fcefc0bcc2ff080f3
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 25412645367
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccce03cc3f1000300c00c4c02
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 25412645547
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02ffc4c020fc4cf1f3c4ff130c73fc00c703c0003000c3f3c31
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0f30fccfce333bcceff38c3f
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 25412645567
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3308cce03cc3f1300b33c000303c00c4f02
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 25415893207
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0233380f30fc400d0000c0000c700d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 25415933207
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c00830ce003cc03f1000033000000c4c03d
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 25415973207
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fccc23008f02333833d0fc703d00c40000300cc00cc733d
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 25422293207
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c023c083f1000030000c43cd
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fc03f03cccf33fcf03f
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 25422373207
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc20cc43f100003c000c43fd
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ff3fcc03f3f380f333cf03f
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 25428645447
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02ffc4c020fc4cf1f3c4ff100c4f3cfcf3c3c0000c3c0cf3c31
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0f30fccfce333bcceff38c3f
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 25444645227
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x4208d95a3168005168c6e50145a3255998e064956523819205998e0644200145a32558001c503506638132058001c5014d8d340b0000000200350000388053402102c350523813205948e064
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x81b00051c801532cd1e35b00050e801400080a5a08df6d65b9637db5900520b3479b94071b5942001c6d65680071b5914d00e6d05b9636568c0000021404000b1c50114d8df6d0508237db59
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 96673879692) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x6e50148dbd08005236f5a00148dbc01598d3370008d32c5c01548d33714d0148dbc00132c70395b66395f800082c70335b66395f8d6d48e57e81b52395fa56d48e57e81b66395f8000020b17
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x256d98d99735b663665e06d98d99781b523665e55998df8335b523665e56d48d9973506637e0e05948df839565237e0db9636636f4208d98dbd68236636f3505237e0e05998df83
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22384370543) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 160725734514) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 6 0x6635238d90148d34cb20b008000), (unpackWindows 12 2 6 0x6e55a042095b81b35b95681635014d005000), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 96673879692) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22384370543) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 160725734514) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 25444645327
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0233f80f3f030031000000c30303f1
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 25444645387
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080310fc7ccc0003c0cfc33fcc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f333f8ffe03cc03f
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 25444645467
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16715c6ad2f5bc571aac01660022ad0059b971ab49d6ee5c6ab2f5bb971aac0000000040275b800eaacbd6e003aab275bc571aac
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ceab8aef1ab7a800073a2cea072ef1ab7a81cbbc6000a0436678002ae2d99e0000869ca0400045a7281000a0001028b3a8000722
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6e003975c002ae2b8cf0166003975e75b800e5d70000e5c5a5c000457169700000434e0c0002e2d38300000021a5c00281cb8cf
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7aae2b8df2cea072e37eb7a81cb8df2ceab8ae37e75bc5715d79d6ee5c575ef5bb9715d7016715c575ef5bc5715d7
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24085206487) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987869256646) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x457172e20039716810d5c56072c0040000), (unpackWindows 7 3 5 0x17ade75bd6f52cea02cc0028000), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24085206487) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987869256646) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 25444645527
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffe03cc03f3308fc20fc4c023c08cfe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 25444645567
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfe03cc3f10003c3c00c4c02
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 25444645587
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fccffe03cc03f30080310fc7cfc0003c3cfff0cfe
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 25447933207
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0233f80f30fc4c3d0003c0000c7c3d
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 25451045207
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff8cfef3f8ffe300bc0200000310fc7c3e
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 25454245207
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc03ff0ffcff03cccfe3ff83f1000003130083f3
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part057
