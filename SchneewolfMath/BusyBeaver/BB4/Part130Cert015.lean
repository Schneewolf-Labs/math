import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1801M : Machine 4 := unpackMachine4 835843397
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc08030203c0b300230f07c3c13c00b30c10030430c1c03c00030300c000f03003003c1
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f300fccc3f3cc0cfc0330c0cc00f3cc33bc30e0c338030e3fc08300e30c38c033
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 835851437
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f03f0cfc003cf0c00f000c303030c30f0
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1cff0ffcc3f0cfcf3f3ffc
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1802tll c1802tlr
noncomputable def c1802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bccd0c0b30203370cdcf04fc1ff04ccd
noncomputable def c1802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc38cce0c3b30e3c38fce
noncomputable def c1802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1802trl c1802trr
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802trl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802trl.values = true := by
  decide +kernel
theorem c1802trr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802trr.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1802trl c1802trr (by decide +kernel) c1802trl_closed c1802trr_closed
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 835859437
noncomputable def c1803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fc33f0c3ccfc303cf0f00f0c3c0c3000c3030f0c03f0
noncomputable def c1803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1f3043c1cf040c1c307ffccff0ffc0004cc1
noncomputable def c1803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1803tll c1803tlr
noncomputable def c1803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf023008302cc0bccd000b0cdc0340cd3337002
noncomputable def c1803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cc0f3c3cccce3f38f0e0c3b30efc38033
noncomputable def c1803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1803trl c1803trr
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1803t⟩
theorem c1803tll_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tll.values = true := by
  decide +kernel
theorem c1803tlr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tlr.values = true := by
  decide +kernel
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1803tll c1803tlr (by decide +kernel) c1803tll_closed c1803tlr_closed
theorem c1803trl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803trl.values = true := by
  decide +kernel
theorem c1803trr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803trr.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1803trl c1803trr (by decide +kernel) c1803trl_closed c1803trr_closed
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 835867437
noncomputable def c1804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cf0c00f000c303030c30f0
noncomputable def c1804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc13ff3ffc33f3cfccff00c1
noncomputable def c1804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1804tll c1804tlr
noncomputable def c1804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b3023c0bf023337ccdff040cdc334302
noncomputable def c1804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc38cce0c3b30e3c38fce
noncomputable def c1804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1804trl c1804trr
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1804t⟩
theorem c1804tll_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tll.values = true := by
  decide +kernel
theorem c1804tlr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tlr.values = true := by
  decide +kernel
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1804tll c1804tlr (by decide +kernel) c1804tll_closed c1804tlr_closed
theorem c1804trl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trl.values = true := by
  decide +kernel
theorem c1804trr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trr.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1804trl c1804trr (by decide +kernel) c1804trl_closed c1804trr_closed
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 835891437
noncomputable def c1805tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fc33f033c00f0c3c3cf03cc0330ccc0c3000c3030f0c3f30
noncomputable def c1805tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c1cff0cfcf3f0ffcfcf333c3cf3c3cc0f0c3c0cf30fc
noncomputable def c1805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1805tll c1805tlr
noncomputable def c1805trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34ccdf3373cd0334fc1ff043c13307cc1cf070cd
noncomputable def c1805trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cccce3f3b0f33c3830ecc3bf02cc08f02303bf0e
noncomputable def c1805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1805trl c1805trr
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1805t⟩
theorem c1805tll_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tll.values = true := by
  decide +kernel
theorem c1805tlr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tlr.values = true := by
  decide +kernel
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1805tll c1805tlr (by decide +kernel) c1805tll_closed c1805tlr_closed
theorem c1805trl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805trl.values = true := by
  decide +kernel
theorem c1805trr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805trr.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1805trl c1805trr (by decide +kernel) c1805trl_closed c1805trr_closed
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
