import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part114
noncomputable def c0M : Machine 4 := unpackMachine4 21207073217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003800203080ce0f0430103040f000c0c3000040cd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 727089237
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000130cc0300c000040330000c0c0300c0c30330
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330700c10c3043c01030070c013300400c1
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc302300080302c0c0b00cd333043cc1003340002
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf0033003ccc30e30038030ec0c380033
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 727089257
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330400c1c0304cc01030070c010f00700010c0300001c0cc000300c0c0033030cc0c001
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cc0033003cf030e00038030e30c3b0302c00080302c0334ccc10f30400cd00008c302
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 727089277
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc330700c1033043c01c3004cc010030700010c0300001c0cc000300c0c0033030cc00c01
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf0033003ccc30e00c3b030e000ccc30200c0b0302000083cc10033700cd30008000e
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 727089297
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040cc100004330cccc300c010c0303330cccc33030000c0303000cc3300c
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3000ccc033303cc030200038cccd303340ccd00008030e
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 727089337
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330fcc303030c3c30cf03fc033000c0c303cc000c
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e00cc333000830203040cd0f3400e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 727089357
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x40c13c30ccc3f30cf03fc033000c0c303cc0c0c
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e00cc33300083020c340cd0f3400e
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 727089377
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc0004c0c3c30ccc3cc0cf000c0c300cc0ff0
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30c0800e03343cd000830e
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 727089437
noncomputable def c8tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c8tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3c33f033cffc0c3cf0f0f3c
noncomputable def c8tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c8tll c8tlr
noncomputable def c8trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f340cdfff00010304ccd
noncomputable def c8trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e00083020038033
noncomputable def c8tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c8trl c8trr
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c8t⟩
theorem c8tll_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tll.values = true := by
  decide +kernel
theorem c8tlr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tlr.values = true := by
  decide +kernel
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c8tll c8tlr (by decide +kernel) c8tll_closed c8tlr_closed
theorem c8trl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trl.values = true := by
  decide +kernel
theorem c8trr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trr.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c8trl c8trr (by decide +kernel) c8trl_closed c8trr_closed
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 727089457
noncomputable def c9tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0004303c000070330000c0303000cc3c330
noncomputable def c9tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330700c103304fc01030070c01f300400c1
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c9tll c9tlr
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf0033003cfc30e00c3b030e000cfc30200c0b030200008fcc10033700cdf0008000e
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c9t⟩
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tll.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlr.values = true := by
  decide +kernel
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 727089497
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10330400013ccf3f33c03004303cfc0f3f030000c0303000cc0333c
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f33c0cff033003cc000e00c3800023c337f0cd00c080033
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 727089557
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc0004c3c3cf0cfc3cc0cf000c0c300cc0ff0
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30c0800e03343cd000830e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 2007097217
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 3287097217
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 4567097217
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 5847097217
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 8407097217
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 9687097217
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 10967097217
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 12247097217
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 14807097217
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc002030800e0c040c100c0c3000040cd
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 16087097217
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0700100c0c300004c01
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30800e00cf00203370cd00080c2
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 17367097217
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030700100c0c300004301
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0038033c0cc0c2c334002300b0c2
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 21207097217
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003800203080ce0f0430103040f000c0c3000040cd
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 22487097217
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc002030800e0c040c100c0c3000040cd
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 23767097217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc002030800e0c040c100c0c3000040cd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 727105237
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10334c0103070c1303000100c303030c3001
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf00e00cc0f3cc08f02000b0020c0800e
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 727105257
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30400100c0c303033001
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf020008302cc0800e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 727105277
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033400100c0c303033001
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc0800e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 727105297
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033400100c0c303033001
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00e0c0b3023c08033
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 727105337
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f300083020038001030400c00c0c3030300cd
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 727105377
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e00040c100c0c3030300cd
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 727105437
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdfff00010307cfc3cf3f3c33f0ffc
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023f37fcd000bccdf0340cd33343cd
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303ccf0e303bc0e0c3bf0e
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 727105457
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cd000700100c0c3030f3c01
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3003803303ccf02c008302cc0bf02
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 727105477
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c103370cd000700100c0c3030f00c1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cff020c0b3023c0800e
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 727105497
noncomputable def c35tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d28e198ab08a6201e2ac1d288078ab08a638662ac2298800048c000000006022938000180758e0000601d28800048c
noncomputable def c35tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806298e2b84d474a38ae1352298e1984d474a38ae2ac229880784d474a201e1351d28e1984d4
noncomputable def c35tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377502132912) c35tlll c35tllr
noncomputable def c35tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe9330cc4503a43c33115314b30cc459452cc331153148f0cc454c52000f0765148003c1d03ac000f0765148f0cc45
noncomputable def c35tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a4cc57115314b315c459452cc571165148f15c4594535c331140e9570cc454c523c571140e90f15c45
noncomputable def c35tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311264263237) c35tlrl c35tlrr
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42769) c35tll c35tlr
noncomputable def c35trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d28e2b86268a638661899d28e1986268a638ae189a298807862694535c571140e95715c4500080001439d288078626
noncomputable def c35trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9452000e38c0eb00003834c52000e38d3148000383001d866252800762b894a001c01e256a5148000383
noncomputable def c35trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879051050) c35trll c35trlr
noncomputable def c35trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe9570c8e303a4cc3238d314d70c8e394535c3238d314b30c8e34c523c3238e5148f0c8e303a43c3238e514b30c8e3
noncomputable def c35trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a55c5638d314d7158e394535c5638e514b3158e394523c5638c0e90f158e34c52cc5638c0e933158e3
noncomputable def c35trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311188801763) c35trrl c35trrr
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62545475811) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311264300101) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18ae30cc0078ae2acc5478ad70c66183c300018000), (unpackWindows 8 3 5 0x3ac0749d28c531001d28a53148000), c35t⟩
theorem c35tlll_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tlll.values = true := by
  decide +kernel
theorem c35tllr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tllr.values = true := by
  decide +kernel
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377502132912) c35tlll c35tllr (by decide +kernel) c35tlll_closed c35tllr_closed
theorem c35tlrl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tlrl.values = true := by
  decide +kernel
theorem c35tlrr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tlrr.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311264263237) c35tlrl c35tlrr (by decide +kernel) c35tlrl_closed c35tlrr_closed
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42769) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trll_closed : every (GhostNGram.checkLocal c35M c35S 2) c35trll.values = true := by
  decide +kernel
theorem c35trlr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35trlr.values = true := by
  decide +kernel
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879051050) c35trll c35trlr (by decide +kernel) c35trll_closed c35trlr_closed
theorem c35trrl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35trrl.values = true := by
  decide +kernel
theorem c35trrr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35trrr.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311188801763) c35trrl c35trrr (by decide +kernel) c35trrl_closed c35trrr_closed
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62545475811) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311264300101) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 23767153217
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0ce030800e00cc0c103f400100c0c300c04002
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 3287169217
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c10f0403d0fc000100c0c3003c0301
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00380ce00080c20f083ce
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 4567169217
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203043c103f400100c0c300fc0301
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0f0800e0338033
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 5847169217
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203043c103f400100c0c300fc0301
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0f0800e0338033
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 9687169217
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203043c103f400100c0c300fc0301
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0f0800e0338033
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 12247169217
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff430103043c10fc0ff000c0c3033c0001
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c333003c0cf03383ce03083c20038033
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 17367169217
noncomputable def c42tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b06cd157c000155455f000054d157c0541a0455f01b0681157c0541b3455f0150680737c06c1a01cdf01b038000180000000006015038000180001401cdf0000501157c0
noncomputable def c42tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8360000e6740000e685290000000c804000000851102a0000e67400555f57c0541b57d5f01506cdf57c06c1b5455f000054df57c06c1b37d5f01b06d5f57c0
noncomputable def c42tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444943058880) c42tlll c42tllr
noncomputable def c42tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a0faa2ad60d83ea8ab5836039a2ad40a822a8ab583608aa2ad40a80008ab583600022ad400022af5290000faa14a40000e6f5290000fabd4a40a80e68ab5
noncomputable def c42tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c1a000208800500738226c1a00010380050000822541a000208a0d83eafab50008000103a0d822afab5836039bead40a822afab502a0fabead5506800040e
noncomputable def c42tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45112294069) c42tlrl c42tlrr
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36341033) c42tll c42tlr
noncomputable def c42trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1506cdf58226c1b37d6089b06d51582200155456089506d515822001537d60880054d15822541b345608950681158226c1a01ce08800501158226c1a0456089b06cd15822
noncomputable def c42trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c1b34550f8005551543e6c1a04550f80054d1543e541b34550f9b06807343e001404550f8005007343e541b57d6089b06d5f5822541a01cd0f9506811543e
noncomputable def c42trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432311842) c42trll c42trlr
noncomputable def c42trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8360000db3c0a800086d702a00000e0e0d8000038302a0000db3c00555f543e541b57d50f9506cdf543e6c1b54550f80054df543e6c1b37d50f9b06d5f543e
noncomputable def c42trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a0fabdb5e0d83eaf6d7836039bdb5c0a822af6d783608abdb5c0a83ea86d78360faa1b5c0a822a86d702a039a1b5e0d80e686d783608aa1b5c0a80e6f6d7
noncomputable def c42trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257005348567) c42trrl c42trrr
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444943057982) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444854315042) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x157d66fad5159a2a0454039beaf455e39bdf5422a81cd000200018000), (unpackWindows 6 3 5 0x20d801506c1aa8340050000), c42t⟩
theorem c42tlll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlll.values = true := by
  decide +kernel
theorem c42tllr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tllr.values = true := by
  decide +kernel
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444943058880) c42tlll c42tllr (by decide +kernel) c42tlll_closed c42tllr_closed
theorem c42tlrl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlrl.values = true := by
  decide +kernel
theorem c42tlrr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlrr.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45112294069) c42tlrl c42tlrr (by decide +kernel) c42tlrl_closed c42tlrr_closed
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36341033) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trll.values = true := by
  decide +kernel
theorem c42trlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trlr.values = true := by
  decide +kernel
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432311842) c42trll c42trlr (by decide +kernel) c42trll_closed c42trlr_closed
theorem c42trrl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trrl.values = true := by
  decide +kernel
theorem c42trrr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trrr.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257005348567) c42trrl c42trrr (by decide +kernel) c42trrl_closed c42trrr_closed
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444943057982) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444854315042) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 21207169217
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0c040c10f043f000c0c3003c0001
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce03083c200383ce
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 22487169217
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203043c103f400100c0c300fc0301
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0f0800e0338033
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 23767169217
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203043c103f400100c0c300fc0301
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0f0800e0338033
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 2007177217
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00080c203380c10f0400100c0c300c040fd
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 3287177217
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00080c203380c10f0400100c0c300c040fd
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 4567177217
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00080c203380c10f0400100c0c300c040fd
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 5847177217
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00080c203380c10f0400100c0c300c040fd
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 8407177217
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00080c203380c10f0400100c0c300c040fd
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 9687177217
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00080c203380c10f0400100c0c300c040fd
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 10967177217
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00080c203380c10f0400100c0c300c040fd
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 12247177217
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00080c203380c10f0400100c0c300c040fd
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 14807177217
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00080c203380c10f0400100c0c300c040fd
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 16087177217
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c13c040c1c304c010c0400100c0c30c007301
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00e033b0cec0080c203f70fd000b0c2
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 17367177217
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04301cc0400100c0c30c004f01
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fc0cec338033030b0c2c3f4002300800e
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 18647177217
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc2fff40020ff4cfdf3f4ffd0f043010307c3000c0c3000040fd
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc33f0cc3ce00380ce00ccc3f
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 21207177217
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003800203080ce0f0430103040f000c0c3000040fd
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 22487177217
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00080c203380c10f0400100c0c300c040fd
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 23767177217
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00080c203380c10f0400100c0c300c040fd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 3287185217
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc03d03f400100c0c300304002
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 4567185217
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2003803303040fd00c0c300004002
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 5847185217
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2003803303040fd00c0c300004002
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 9687185217
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc0c103f400100c0c300c04002
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 16087185217
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f70c13c040c130f4c010c0400100c0c30c007301
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc033033b0ce00ff3c23f0b0c2c0080c20f0800e
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 17367185217
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02030b0fdc0f40fd00080c1c30400100c0c30c00403d
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cc03fc0fc00e303b3c233083c23f08033
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 21207185217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0c040c10f043f000c0c3003c0001
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce03083c200383ce
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 22487185217
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00cc03f00380c20f080ce03f40c10f0400100c0c300c04002
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 727193237
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304ccc00c0c30c033ccc
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c3f400200383f3
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 727193257
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cccf3c3f4002003bcf3
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 727193277
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c1f33000100c0c303333001
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3003b00ec3f4002c008033
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 727193337
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30c0c0c30f0c33c0ff000c0c303cc000c
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e00cc333000830203040fd0ff400e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 727193377
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30c0800e03f43fd000830e
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 2327041217
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f030800e03380c10f0400100c00f00c04002
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 3607041217
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f030800e03380c10f0400100c00f00c04002
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 15127057217
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803303080cd000800e0f0430103040f000c0c30000400d
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 15127065217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003800203080ce0f0430103040f000c0c3000040cd
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 15127073217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003800203080ce0f0430103040f000c0c3000040cd
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 15127097217
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003800203080ce0f0430103040f000c0c3000040cd
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 15127113217
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c10033403010ffc00001003040cf00f3c000f0000c030300c3c033f0
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0f33000cc0333000fc000e0033800c203f340002033080cce
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 15127137217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3043c1fc073013c040c1f004001c0040f000c0c30c3c0301
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f033b0c2003b0cec00b0fd0008c3d3f07fc103f40c2
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 15127145217
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c070f000c0c3003c0cf0
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f73c103070c10f04fc1
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc230080c2c30b3fd03f70fd0ff4002
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fccce30380cec338033
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 15127153217
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0c040c10f040f000c0c30f0c0001
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00cc03f30fc00ef3f400203080ce
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 15127177217
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f003800203080ce0f0430103040f000c0c3000040fd
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 16407041217
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f01000700100c00f0c3c0c01
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00e033b0cec0080c2cf04fc1000b0c2
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 17687089217
noncomputable def c86tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c86tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc07001cfc0ff00004c01
noncomputable def c86tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c86tlll c86tllr
noncomputable def c86tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc0373c1c304cc10f04fc1
noncomputable def c86tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b002300b3cd03370cd0f34002
noncomputable def c86tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c86tlrl c86tlrr
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c86tll c86tlr
noncomputable def c86trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b3c23f08cc23c080c2c3083c2
noncomputable def c86trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3b0ce3338f0e303830ecc380ce
noncomputable def c86trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c86trll c86trlr
noncomputable def c86trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f3c3cc3333f38033c0cf333
noncomputable def c86trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c86trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c86trrl c86trrr
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c86t⟩
theorem c86tlll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlll.values = true := by
  decide +kernel
theorem c86tllr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tllr.values = true := by
  decide +kernel
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c86tlll c86tllr (by decide +kernel) c86tlll_closed c86tllr_closed
theorem c86tlrl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlrl.values = true := by
  decide +kernel
theorem c86tlrr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlrr.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c86tlrl c86tlrr (by decide +kernel) c86tlrl_closed c86tlrr_closed
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trll.values = true := by
  decide +kernel
theorem c86trlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trlr.values = true := by
  decide +kernel
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c86trll c86trlr (by decide +kernel) c86trll_closed c86trlr_closed
theorem c86trrl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trrl.values = true := by
  decide +kernel
theorem c86trrr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trrr.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c86trrl c86trrr (by decide +kernel) c86trrl_closed c86trrr_closed
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 17687169217
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc070010c04f013fc03f0cfc30f000c00f033c0001
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c20c080023008f020ff433dccf403dcf04fc1c0f73fd
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380330f3b0ce333b3ce3c38c0e0c38fc20f0b3c200380ce
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fc3f3cfcc0f30ccf333c3cf03f
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 17687193217
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6eaa7110000000c8040006ead20100000029c440004f756b800000000601d6c800999800010dd5ae000700099d8
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c0002ca9d6c8000302000800014380eb2670de5000004cdce40eb4210de503ad38437940eb0133de5
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222457) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d6c813386e75b308421b9d6cce1086e75b299c21b80024f75536001d0dd6ca80074f75b2a00090dd54d8007000954e
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c99eeb6c007421badb001d386eb6c0eb4e1bcd703ac000120c0eb0000ca703ad086f35c0eb267bcd7
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3131836466307) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879087914) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x99ee70dc21b9eeb0dd4099a6709c2108400048000), (unpackWindows 4 3 5 0x75b207580070000), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222457) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3131836466307) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879087914) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 18967041237
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003800203080ce03040010c0400c00c00f003303c1
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 18967041277
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03f03380c200380330f0430103040cc00c00f00004002
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 18967041337
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf333f0c0c30f0c033000c30300f000c03300fc3c0c
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3830e0c080c20f080c10f040013f33fcc0c04002
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff303cccf3f3cc3333cccc330f38033f0cff33
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3f00fcc3f0cfc0ff
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 18967041357
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03f03380c200380330f0430103040cc00c00f00004002
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 18967041377
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc10000800c100c040f0100f0430cc0000403f0000c000f0003300c01
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f003fc00f30c0ccf033000fc00ce00f38000e0030803c200c380033
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 18967041397
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e03383ce03083c20f040020c0800e
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 18967041537
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc20f040020c07ffc00040c10ff0cfcf3f03f000c00f003f0ffc
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc33f0cc3ce00380ce00ccc3f
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 18967041557
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03f03380c200380330f0430103040fc00c00f00004002
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 18967041577
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x80f010030403c10c3f00001000c000f0003f00301
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf033000fc303f00f38003300f08000e003383033
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 18967041597
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0800e00080c10f040c20004cfcf3f03f000c00f003f0301
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3f300fcc330f38033f0cfc3f
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 15255097217
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc002030800e0c040c100c0c3000040cd
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 15255113217
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400c10033403cd0cfc03ff0000c030300c3c00001
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03ccc003f00cfc0033003080cc2000380333
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 15255177217
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00080c203380c10f0400100c0c300c040fd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 19095041217
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e0338033030400200c00010c040c2
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 727993237
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304ccc00c0c30c033ccc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc033c3f4002003b033
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 727993257
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c13333ccc00c0c30f030001
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1176169497
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10004301030403c00c0c3003c0c3c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccce30cc00e033403203c80ce
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 408169597
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff003c0cf00fc3cc0cf000c0c300cc0ff0
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3003830e030c03203040cd0f34332
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 20504193257
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c04c0c00040f000c0c30c3c3001
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce00ff0f200380cec334032cf04fc103340f2
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 20504193457
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c13c04301cc07f01c004c3c00040f000c0c30c3c3c01
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce00fc00e03cb0f2033b0cd00cbfc1cf04fc10337032
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 24728193217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400103040cd3cc0cf000c0c300cc0ff0
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c30cc800e0c383c3
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 24209217
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3830e00c80cd0f343320004cf03fc033000c0c303cc00c1
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 88217297
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c0c303033001
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0f20038032c3040cdc3340f2
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 152217297
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c0c303033001
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0f20038032c3040cdc3340f2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 216217297
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c0c303033001
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0f20038032c3040cdc3340f2
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 280217297
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0400100c0c303033001
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000c0f203370cd00cb0f2
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 408217297
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec00c0cd00c80f2000430100c0c3030300c1
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 472217297
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013004301cc0400100c0c303033001
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303cb0f20038032c3040cdc337032
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 728217297
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c0c303033001
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0f20038032c3040cdc3340f2
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 792217297
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013004301cc0400100c0c303033001
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303cb0f20038032c3040cdc337032
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 920217297
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f01000700100c0c303030301
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33003b03330cc0f203370cd00cb0f2
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1112217297
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01000700100c0c303030c01
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0f2003b00e00cb03233040cdc3340f2
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1176217297
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b03333c803203cbcf203040010c04c0c00c0c30f0300cd
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 88217497
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc04001c004c3000c303030f0c01
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03bc0303cb0f2003b0cd00cbcc1c304cc10337032
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 152217497
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c0400100c0c3030f3001
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0f20038032c3040cdc3340f2
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 216217497
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c0400100c0c3030f3001
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303cb0f20038032c3040cdc337032
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 280217497
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f01000700100c0c3030f0301
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030038003c00c0f203370cd00cb0f2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 408217497
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xef00c0cd00c80f2000430100c0c3030f00c1
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 472217497
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xef00c03230340cd03c83010304c3c00c0c30000400d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 536217497
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef00c0f2033403200383010304c3c00c0c30000400d
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 728217497
noncomputable def c129tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa6a01ea2c2a9a800048c03a601ea2c269a807a8b003b200006000e9800048c000000006026938000180aa4e000060269a800048c
noncomputable def c129tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a6ba66931269a807a4c4aa6a01e93100e9e99a4c49a6ba8ea2c2a9aea3a8b09a6ba66a2c2a9ae99a8b003a7a8ea2c00e9807a4c4
noncomputable def c129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62790412464) c129tlll c129tllr
noncomputable def c129tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa6a01e98953548003d1d03a601e989669a807a6250000000c804000000a71103a7a8e931269aea3a4c4aa6ba8e9311d348003d1d
noncomputable def c129tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x70f4cb4d000001d9ce400069967390001a8d9ce669aea3a6259a6ba669896a9ae99a62503a7a8e9896a9aea3a625
noncomputable def c129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62790411813) c129tlrl c129tlrr
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927802033348) c129tll c129tlr
noncomputable def c129trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d531d33555d34b34cd554d52cd33555d34c74cd55001d1d46d35d348f4cd55001d1d32d340070f51b4d001ccd46d353548f4cd55
noncomputable def c129trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c3d32768002000050e001c00032a800700039da74d31d47555354c751d554d523d47555d34b351d554d52cd475540070003b65
noncomputable def c129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2006973750613) c129trll c129trlr
noncomputable def c129trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d523d32badd348003aeb4d52000ebadd348f4caeb001d1d46769d348000383001d1d327680070f519da001ccd467693548000383
noncomputable def c129trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1354c751aeb74d2cd46bad354b351aeb74d31d46badd348f51aeb4d52cd32badd34c74caeb4d531d32bad3548f51aeb
noncomputable def c129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007011478251) c129trrl c129trrr
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1932839386) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1932839757) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8eb4cd007a8ea2cd447a8c74c66983d300018000), (unpackWindows 7 3 5 0x154d669a81d3001c9aa5d348000), c129t⟩
theorem c129tlll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlll.values = true := by
  decide +kernel
theorem c129tllr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tllr.values = true := by
  decide +kernel
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62790412464) c129tlll c129tllr (by decide +kernel) c129tlll_closed c129tllr_closed
theorem c129tlrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrl.values = true := by
  decide +kernel
theorem c129tlrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrr.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62790411813) c129tlrl c129tlrr (by decide +kernel) c129tlrl_closed c129tlrr_closed
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927802033348) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trll.values = true := by
  decide +kernel
theorem c129trlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trlr.values = true := by
  decide +kernel
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2006973750613) c129trll c129trlr (by decide +kernel) c129trll_closed c129trlr_closed
theorem c129trrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrl.values = true := by
  decide +kernel
theorem c129trrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrr.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007011478251) c129trrl c129trrr (by decide +kernel) c129trrl_closed c129trrr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1932839386) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1932839757) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 792217497
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04301cc04f01000700100c0c3030f3c01
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303cb0f20038032c3040cdc337032
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part114
