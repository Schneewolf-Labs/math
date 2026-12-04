import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c0M : Machine 4 := unpackMachine4 541148677
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c00e000cc02000b002f0080cd03c70f100c403030c0c3cc0c70cd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1181148677
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f1003700d00c703100c0c3030f00f1
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f30800e00cf0c2000bc020308cc2
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 445148677
noncomputable def c2tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c2tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c0ccf3333c3ccf0c33c0c0f0033cc0cf3c33c
noncomputable def c2tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c2tlll c2tllr
noncomputable def c2tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c7ccf10f3c73cf1033c70cf1f00c400f1c03c4ccf1
noncomputable def c2tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdf0c3400cdc0334030d00034c00df0034c30d
noncomputable def c2tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2tlrl c2tlrr
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2tll c2tlr
noncomputable def c2trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0008fccdff3340002f33343ccd033370ccd333373ccd
noncomputable def c2trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc2fc3080cc2c330b30c20030b00c20c308f0c2
noncomputable def c2trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2trll c2trlr
noncomputable def c2trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc030cc33ef0cf800c3c00f8033e3f30bfcc2000fb033e
noncomputable def c2trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc30f30f3cc33f30cccc3f030c0cc3c330fccc3
noncomputable def c2trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c2trrl c2trrr
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2t⟩
theorem c2tlll_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlll.values = true := by
  decide +kernel
theorem c2tllr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tllr.values = true := by
  decide +kernel
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c2tlll c2tllr (by decide +kernel) c2tlll_closed c2tllr_closed
theorem c2tlrl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlrl.values = true := by
  decide +kernel
theorem c2tlrr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlrr.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2tlrl c2tlrr (by decide +kernel) c2tlrl_closed c2tlrr_closed
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trll_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trll.values = true := by
  decide +kernel
theorem c2trlr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trlr.values = true := by
  decide +kernel
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2trll c2trlr (by decide +kernel) c2trll_closed c2trlr_closed
theorem c2trrl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trrl.values = true := by
  decide +kernel
theorem c2trrr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trrr.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c2trrl c2trrr (by decide +kernel) c2trrl_closed c2trrr_closed
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 509148677
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c00c7031f3c0ff000c0c3033c3ff0
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33730d3c37f0dc3c400d3cc7f3103c430d
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c3tll c3tlr
noncomputable def c3trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c2ff340020f373cd3f37c02
noncomputable def c3trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3cff80c303fb0fe0ffb0c3
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trl.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trr.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 573148677
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c03e030cf020c0b302fc0b0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1213148677
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03e03ccfc20f0b3c2ff0b0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 12032356677
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c003c00cc02000b002f0080cd03c70f100c403030c0c3cc0c70cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 12672356677
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c400dc03703100c0c3030f00f1
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cccc2f0080c2c30bcc2
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 20483556677
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303103c7c3c33f3cfc03c30f000c303030c0c3c
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e00fc0cdc337c02cfc4ff133c7cf10fc7ff1
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 20486756677
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c70f000c0c3003c0c3c
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337c02f03bff10fc73f13fc40cd
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 20489956677
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc00c7031c3c0c3c00c0c3003c0cfc
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002f00bc0effc40cd0fc73f13fc70cd
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 20499556677
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f3031c3c0c3c00c0c3003c3c3c
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337c02f03bff10fc73f13fc40cd
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 20505956677
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f100c7031c3c4c3c33f00f000c0c30c3c3cfc
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03803f003b00e303b002300b0cdffc40cd000bc02
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 20509156677
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f13c3f3f0fcf00c4303c003f000f0000c33030f03c030fc
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fc003fc00fc303f0c038f00efcfc7c0cd3c00bf00e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 20515556677
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f1f3f0ffc30f3c3c33f3ffc
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdc334ccd3fc7ff10337ccd
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03ff0fbcfefffb03f
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 20518756677
noncomputable def c15tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x5ded6b8b0000055ad6b8b00000506d6b8b0000055ed6b8b0000050000048c00000000001802a4c5000001809a725000001800153302d6b8b0
noncomputable def c15tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a6690016b8d00000502d6b4c4000055ad6b4c400005dad6b4c400000dad6b8b84cd390000b8b8000005ad6b8b8000a95ad6b8b8015330000b4c4
noncomputable def c15tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23252952987832) c15tllll c15tlllr
noncomputable def c15tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x153902d7b8d8000a9def6b8d0015390001b8d8015390017b8d8000a906f6b8d0000a902f6b8d0000a95af6b8d0000a9daf6b8d0000a95ef6b8d0
noncomputable def c15tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x153906f7b8d80153902f7b8d8015395af7b8d801539daf7b8d801539ded7b8d801539dad7b8d80153906d7b8d8015395ed7b8d8015390037b8d8
noncomputable def c15tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23336081406168) c15tllrl c15tllrr
noncomputable def c15tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 725853059280) c15tlll c15tllr
noncomputable def c15tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xdad7171501526000037154cd3900003715000005ad71715000000000328101539def7b8d801526000002814cd3900000281000005ad71281
noncomputable def c15tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x15395ad6bb2d015390000bb2d015390016bb2d0153902d6bb2d000055ed716250153302d71625000055ad716250000506d7162500005ded71625
noncomputable def c15tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 725850986905) c15tlrll c15tlrlr
noncomputable def c15tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x15395ef6bb2d015395af6bb2d01539daf6bb2d0153906f6bb2d015390036bb2d0153906d6bb2d015395ed6bb2d01539ded6bb2d0153902f6bb2d
noncomputable def c15tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xa95ef71a65000a9daf71a65000a906f71a65000a902f71a65000a95ad7174d2a66900171a65000a900371a65000a95af71a65
noncomputable def c15tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23338298030893) c15tlrrl c15tlrrr
noncomputable def c15tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23338228824877) c15tlrl c15tlrr
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23336150612184) c15tll c15tlr
noncomputable def c15trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa9ded6bcae000a9dad6bcae000a906d6bcae000a95ed6bcae000a902d6bcae000a9000003022a66900000cae000a90016bcae000a95ad6bcae
noncomputable def c15trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a7365ed6bdaf2a7365ad6bdaf2a736dad6bdaf2a73606d6bdaf2a7360016bdaf9a72e0000058f2a73600000daf2a7360000bdaf2a73602d6bdaf
noncomputable def c15trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 744154623640975) c15trlll c15trllr
noncomputable def c15trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a7360017bdaf2a7365ef6bdaf2a736def6bdaf2a7360001bdaf2a736daf6bdaf2a7360036bdaf2a73602f6bdaf2a7365af6bdaf2a73606f6bdaf
noncomputable def c15trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a736daf7bdaf2a7360037bdaf2a73602f7bdaf2a7365af7bdaf2a7365ed7bdaf2a7365ad7bdaf2a736dad7bdaf2a73606d7bdaf2a736ded7bdaf
noncomputable def c15trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 746800371187119) c15trlrl c15trlrr
noncomputable def c15trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 746804062109103) c15trll c15trlr
noncomputable def c15trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xe5ad6b5c70000e02d6b5c70152e02d6b5c7000ac5ad6b5c72a66c0016b5c72a7365ef7bdaf2a736def7bdaf4cd340000b5c7000ac02d6b5c7
noncomputable def c15trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xac5af6b5c70000eded6b5c7000ac0036b5c7000ac02f6b5c70000e06d6b5c7000acdad6b5c70000edad6b5c70152edad6b5c70000e5ed6b5c7
noncomputable def c15trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23288836699591) c15trrll c15trrlr
noncomputable def c15trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x153406d7b5c70153402d7b5c7015345ad7b5c701534dad7b5c7015340001b5c7000ac06f6b5c7000ac5ef6b5c7000acdef6b5c7015340017b5c7
noncomputable def c15trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1534def7b5c70153406f7b5c7015345ef7b5c7015345af7b5c701534ded7b5c7015340037b5c70153402f7b5c701534daf7b5c7
noncomputable def c15trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23314673677767) c15trrrl c15trrrr
noncomputable def c15trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 742407976391) c15trrl c15trrr
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 746800440393135) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 729590209125) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 31 4 5 0xdef7b5ef7b06f7bdaf7b5af7b02f7b0037bded7b5ed7b06d7bdad7b5ad7b02d7b0017b0001bdef6b5ef6b06f6bdaf6b5af6b02f6b0036bded6b5ed6b06d6bdad6b5ad6b02d6b0016b0000b00000), (unpackWindows 8 4 5 0x4cd3901539015332a669000a9015260000500000), c15t⟩
theorem c15tllll_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tllll.values = true := by
  decide +kernel
theorem c15tlllr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlllr.values = true := by
  decide +kernel
theorem c15tlll_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23252952987832) c15tllll c15tlllr (by decide +kernel) c15tllll_closed c15tlllr_closed
theorem c15tllrl_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tllrl.values = true := by
  decide +kernel
theorem c15tllrr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tllrr.values = true := by
  decide +kernel
theorem c15tllr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23336081406168) c15tllrl c15tllrr (by decide +kernel) c15tllrl_closed c15tllrr_closed
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 725853059280) c15tlll c15tllr (by decide +kernel) c15tlll_closed c15tllr_closed
theorem c15tlrll_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlrll.values = true := by
  decide +kernel
theorem c15tlrlr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlrlr.values = true := by
  decide +kernel
theorem c15tlrl_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 725850986905) c15tlrll c15tlrlr (by decide +kernel) c15tlrll_closed c15tlrlr_closed
theorem c15tlrrl_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlrrl.values = true := by
  decide +kernel
theorem c15tlrrr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlrrr.values = true := by
  decide +kernel
theorem c15tlrr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23338298030893) c15tlrrl c15tlrrr (by decide +kernel) c15tlrrl_closed c15tlrrr_closed
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23338228824877) c15tlrl c15tlrr (by decide +kernel) c15tlrl_closed c15tlrr_closed
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23336150612184) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trlll_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trlll.values = true := by
  decide +kernel
theorem c15trllr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trllr.values = true := by
  decide +kernel
theorem c15trll_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 744154623640975) c15trlll c15trllr (by decide +kernel) c15trlll_closed c15trllr_closed
theorem c15trlrl_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trlrl.values = true := by
  decide +kernel
theorem c15trlrr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trlrr.values = true := by
  decide +kernel
theorem c15trlr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 746800371187119) c15trlrl c15trlrr (by decide +kernel) c15trlrl_closed c15trlrr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 746804062109103) c15trll c15trlr (by decide +kernel) c15trll_closed c15trlr_closed
theorem c15trrll_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trrll.values = true := by
  decide +kernel
theorem c15trrlr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trrlr.values = true := by
  decide +kernel
theorem c15trrl_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23288836699591) c15trrll c15trrlr (by decide +kernel) c15trrll_closed c15trrlr_closed
theorem c15trrrl_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trrrl.values = true := by
  decide +kernel
theorem c15trrrr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trrrr.values = true := by
  decide +kernel
theorem c15trrr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23314673677767) c15trrrl c15trrrr (by decide +kernel) c15trrrl_closed c15trrrr_closed
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 742407976391) c15trrl c15trrr (by decide +kernel) c15trrl_closed c15trrr_closed
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 3) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 746800440393135) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 3) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 729590209125) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 20521956677
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c70f000c0c3003c0c3c
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337c02f0fbff10fc73f13fc40cd
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 20531556677
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c70f000c0c3003c0c3c
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337c02f0fbff10fc73f13fc40cd
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 20534756677
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc7ffc33f3cfc3ff3031
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c18tll c18tlr
noncomputable def c18trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccdffc40cdc337ccd
noncomputable def c18trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03ff0fbcfefffb03f
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18trl.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18trr.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 20537956677
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfccfc0c3c33f30f000c0c3003c03f0
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f1fff303103c43f1
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ecf08fc2ff0bc02c3343cdcf343c2
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fcffef3f83fecffbffe
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 20541156677
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0ff0ffc0c3cc3c03f000c0c3003c33f0
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1fff30310ff33fc3ff00f1
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc02f0f8cfecf34fcd03370cd0f37fcd
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccfffff803f03ffcff
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 24704356677
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f0033c0c0f0f330fccc0f03cf0cc0033030cc3c030000c0c030cc0c03330
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00df0034fcf1033c43cf1ff3c430f13c3c7c0313ccf3f33c003c7f0f1
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf308fcc23c30bf0020c30bf0c2ff3343ccd3f337c0cdf0c34c0cd03334f002
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cff003f3f30ffcc300cfc0cc3c330cc0c3c000f00c3f030c3cc3
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261314) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261314) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 24832356677
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30cf020c0b302fc0b0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 25472356677
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3c3ccfc20f0b3c2ff0b0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 372677
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15201c2a600002aac79400010ab1e50002800048c0000000060126280001800000aab0600002aaac48c
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a4c000e05400000032810001560ca040078e0aac8001ea52ab20054c14aac8001f052ab20a930000281
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22726093512) c24tll c24tlr
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e38564c8054c155932001f05564c8054a95593203e401c15540548000302001ea5564c8a990e0a5552a6505295540f9414a5552a64a5295540028e156250000a5558f4000415563d03e4a5295540f90e0a555
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 714429989) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70ac15552aa01c15560e0a8294a5280018000), (unpackWindows 5 3 5 0xf015254980028000), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22726093512) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 714429989) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 388677
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf02fc08302c337c02cc080f1c3c4c3c00c0c30c0c40cd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 67596677
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c703133f3cfc03c70f030f0c3000c303003c3c3c
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f038303cc0c0cdc334ff10fc73f1ffc7c02
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 70796677
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7cfcc0c40f1c3c0c3c00c0c3003c0cfc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c337c023fc7ff10337c0e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 73996677
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f100c703103c4c3c33f00f000c0c30c3c3cfc
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc0e0c0f303c3370023fc7ff10337c02
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 77196677
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7cfcc0c40f1c3c0c3c00c0c3003c0cfc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0030c0f303c337c023fc7ff10337c0e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 83596677
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4cfcf3f3031c3c0c3c00c0c3003c3c3c
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc0e0c0f30303370cdcfc4ff1ffc7c02
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 89996677
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c703103c43f1f3f0c3c33f00f000c0c30c3c0031
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc0ef03b3030038c02f00800203370cdc00b00e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 105996677
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7cfcc0c40f1c3c0c3c00c0c3003c0cfc
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c337c023fc7ff10337c3e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 109196677
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c703133f3cfc03c70f030f0c3000c303003c3c3c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303f0fbc03cc0c0cdc334ff10fc73f1ffc7c02
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 115596677
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7cfcc0c40f1c3c0c3c00c0c3003c0cfc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c337c023fc7ff10337c3e
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 121996677
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfccfc0c3c33f30f000c0c3003c03f0
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc70f1fff303103c43f1
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3f0bfc2f0f83c20f373cdf00b3c2
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fffe0ffb3fe3ff8303
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 128396677
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303c337c02cc0c0f1c3c4c3c00c0c30c0c40cd
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 192396677
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f100340cd00c703100c0c3030f00f1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0c003f0080c2c30b003
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 1536396677
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30cf030c0f303fc0f0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 2816396677
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100c0c3030f3031
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30cf03f008303cc0ff03
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 4096396677
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c3030f3031
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30cf03f008303cc0ff03
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 7936396677
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf130f3c3c00c303030c3031
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303c337c020c0cf03
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 10496396677
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c3030f3031
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303c00bc020c0cf03
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 14336396677
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30cf030c0f303fc0f0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 15616396677
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334cf103c70f1f3c7c3cc0c7c3000c0c3030f0c31
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30c03fccfcf03fc0c303f337c02cc0c0c3
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 16896396677
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030f00f1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30cf03f008303cc0ff03
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 22016396677
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30cf030c0f303fc0f0cdc3c40cdc0c403030c0c3c03c7c02
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 23296396677
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00800d03370cdc0c40f100c0c3030f30f1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03030f0c30c0f303c308003c00cf03
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 384396677
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3023cc0fc0cd003c7c0f13c0083c3ccf0f0303c000c33030cc0f3c031
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 1728396677
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa9300036159a4c000d85669300002814db23651310a9300002810000000ca040070d948a84d9c36522a0002800048c0000000060126280001804da6000123000c8d944c4
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb4d201b286f29b328a74fb65201b2d48000328a717015201b286c0548000302b4d20000c080003291cb94da6365149729b00039b1ca6cca472e4194806cb52
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685327653) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b2801b00018000), (unpackWindows 12 3 5 0x4db2006729b26d3b6520ca6d3480a99a4c54980028000), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685327653) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 3008396677
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17760a04ab300002810000000ca040005dc8281000aebbae80109806ebd0000000006016628000180000a0001630002baeebe0
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3aeec430000ebb900c0003a8c817015601ba86c0080dd774d0001775dc540028dd462d002037526c40558000302
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735244728085) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1775c6eb8dd475dc01b80018000), (unpackWindows 5 3 5 0x10015655980028000), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735244728085) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 4288396677
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab3000371500019765c54ab300002810000000ca0400065c8281000aecbb28214d80039b8000000006016628000180000a000163000e8e6ecd8
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2039bad4c0003b2e4030000eb3205c055806eb1b00013765dd405580003020001375bb0410a006edd9042801cddb40080dd6a32
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685598253) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65d99bb23758039bb2e1cdc01b80018000), (unpackWindows 6 3 5 0x10a0010015655980028000), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685598253) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 8128396677
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29c32812a4c000d855368b2acac82a4c0000a040000003281000a0001230002c94e48c00000000601262800018000012538601368806cac8
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x152cab256c054b24ab3a0000c929c5c054806c91b2a6c3655914a9b5595645000b5649494a9b0d928a92a6d564a2a40548000302
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685319461) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aca8d95ab24364a4a732ac00d8c9280018000), (unpackWindows 5 3 5 0x1536015254980028000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685319461) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 10688396677
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4dd42812acc000dc54ab300002810000000ca040005dc8281000aebbae8006c8dd49b0000000006016628000180000a0001630002d26ebd0
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x149ba86c0003aee4030000ea3205c055806ea1b000cea4dd9405580003020001775dc540028dd462d000cea333040005190302
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81622805) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eebcdd71ba8ea4dd77526e00dcea300018000), (unpackWindows 5 3 5 0xab2acc00180028000), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81622805) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 15808396677
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca0669a000050d2a4c0000a041b9806e4e4dee601b939269a0000281dc6601bb363719800acd8046601bb3613428000180000000006012628000180000a00012337b9800a4e4
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bd81599b9def605666e41b88dd69b1dee2055a6c40088dd69b1dee2375a6c41b98dd6625dee637598977b981566259a68000dc541b98156625000a37598941b881569b1
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726654793493) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54806eb1b0036acbb71f7348003a3a01520000c0b7348000a2a0000eb3225c0088dd974d06e23765d341b8815974d06f637666e77bd8dd99b9dee20565d377b88dd974d
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3734800ab53dcd201bad4c1bdbacc8cfdef6ab3233c00dbacc8cfdef6eb3233f7bdbb2edc70036ab3233c00dbb2edc7def6acbb71c0003b2edc706f6ecbb71c1bdaacc8cf
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119633276359) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3638401465) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1bb205646eb015600dc00280018000), (unpackWindows 14 3 5 0x37bd837b003734d37b98373dee20dc4008ee69015254980028000), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726654793493) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119633276359) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3638401465) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
