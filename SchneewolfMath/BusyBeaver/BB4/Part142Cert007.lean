import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c509M : Machine 4 := unpackMachine4 21231843237
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x63c01b2cf2b8f006cb3cac6c01ce6c31eb00039b0046c01ce6c3758806cb3c00120192c73755000050c026c000e642aa50000180000000006014a50000180aa940001432b1b00039b0
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaa94000d8a77550003629dd70363fdd2bbab1fdc6c0030363fdd000000032010000c7f71b01ba807354caeea01cd5301ba800354cdd6239b2cf3755000354caeea000d5301bab1fdc6c
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296826684) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x139b37181bace6cdc606ea39b37181ba806c7aaaeea01b1eaabba8e6cdc6000039b369b7588e7365900000190e0ab8f0073659dd6201cd96418f0073659002239cd967755006c7aa
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6eb363e38ebbacd8f8e3dd76363fb5f75d8e73ab30036363fb5c0004d8f8e3dd7601ceacebba8d8f8ab003601ceacc0000c87483003039b1feb75c0e6c7fa06ea363e2ac00d8e73ab3
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005082947014) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208432217) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ce601cc6c78e6c00d801900018000), (unpackWindows 14 3 5 0x2b8f031edd76006f75c0018aeea0dd77588011dd5555280048000), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296826684) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005082947014) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208432217) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23791843237
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1f3070c133043c1ff333cc3f33cccc330ccc0f300c1
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c510tll c510tlr
noncomputable def c510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffecff8ffefcfb33e3cf83feffcb3f23fcbf32ccc8f320fc833e
noncomputable def c510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfcf3c3cccf30fcc0ff
noncomputable def c510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c510trl c510trr
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510trl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trl.values = true := by
  decide +kernel
theorem c510trr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trr.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c510trl c510trr (by decide +kernel) c510trl_closed c510trr_closed
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 25071843237
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f0c3c033000c3030ccc33f0
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f3040c13f33fccc307ccc0f330ccfc300cc33333cc
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf3e0cfb33efcfb3323ccbfc1cf04fc10ccbf32
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f3cc3f33fcf0ff
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 758243237
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc833e0f040c13304fc130330f0cfc333000c303003c0f0c
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 761443237
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfc10304cc10ccb3f0303333000c3030c3c0f0c
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
