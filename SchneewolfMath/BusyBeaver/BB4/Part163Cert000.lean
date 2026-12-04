import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c0M : Machine 4 := unpackMachine4 403949137
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c400fc033f0303c000c0f03000fc0333c
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000cf0ce3f338f0020c0f430fd0cff4f00e
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 10653548817
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203f4cfdf3f40f100c0c30f0c0c3d
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0030038c0ef03b003
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 11933548817
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c003303bc0ec00fcfd03f4cfd03c403030c3c3030f7c02
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 23453548817
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f130f4f3000c0c30f0c3f30
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cc2f30bf0233f7cfdf0080c2
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3tll c3tlr
noncomputable def c3trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f0030c0ccce3c3bf0e033bcce
noncomputable def c3trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f00ff03f30fc33f
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trl.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trr.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 435948877
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c03f03fc00f000c0c30f0c0cf0
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f130f4fcc3333ccc0f33fcc
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00fb03e30fbffdf3f43fd3ff7c02
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefff83fec3f8cfef3fb3fe
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 435948937
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f430fd0f33000f10c0f4f33000c300c30000c0f0303f0c030cc
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c3f330fc003f300fc3033c0f8fc3e3c008fc023cc08f33e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 435948977
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00300cf8f33e3c00830fd0f3f4f03e00fc43ccc003c40cf0000c0f0300c330303d
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 435949137
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc0fc00fc00c0c30f0c0cfc
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00cc3ef0fbcfef3f4ffd30f40fd33f7c02
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 435949157
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d03f40f13ff3ffc0fc4cfcf3f3c3000c0c3003f03fc
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00333fbcfe3ffbc0230f8ffdf3f43fdfff7c3e
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 435949177
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400f103fc4303d0c3f033fc000c0f03003fc03ffc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0033cff80ffe3fff8f0fe0fff4f0023c0f803fe
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 11962348817
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc023fc083cfd0f0f430fd3c008ff30003c40c30000c0f0303f0c0303d
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0c03cff300c0f03f3c0c3cfe00ff8ff3e3c0f8fc3e0c3fbc003
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 10685548817
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302300bc0233f4f3d03f7cfd03c4f30fcc3c3000c0c300cc0c3d
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccfc03c0c3c30f30fc00cf3efcfbc3ef308c3e0cfb303
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 11965548817
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f008f3020c3f43cfd3c00800f10c0f4fc30000c0f0303ccc03c3d
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33fc0c3f330c030f0300fcc033f0f8f33ef000fc303
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 23485548817
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f4f3d0cc0f3000c0c30f0c3f30
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0f08fc2ff08cc2f3f7c02fc0bcc2
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f303c30c3c33ffbffe3cfbf3e0ffb003
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffccfc0ffc3ffcff
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 8256748837
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c0c00c30300033c0c
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc03f0f7c02c00fc03
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 8256748857
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00c43031c00c7f00c000c4c031cc033c00c0c033000c000c0000c30030f00c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03c300f3c00ff003cc03c303d3c00800f13c0c7f031c03c7c003
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 8256748877
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0003f000cf0030c0f40002000c0000c003c4f002
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 8256748897
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00ff0080f130f4c0c00c000cf030003
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 8256748937
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc03c00cc03003c0f130f4c0c00c000cf033c02
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 8256748957
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30c7c3103c7c0c00c000c3030031
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303f003f0f4c02f008c03
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 8256748977
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0003f000cf0030c0f40002000c0000c003c4f002
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 8256748997
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00ff0080f130f4c0c00c000cf030003
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 8256749057
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300fc02c00fc0303c4c31f0c4c3c00c003cf0f0c3d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 8256749077
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00f30080f130f4c3c00c003cf0f3c02
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 8256749097
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc03c00cc03003c0f130f4c3c00c003cf0f3c02
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 8256749157
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc0033c00c303d000c0003c003c4f002
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 8256749177
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fc0033c00c000f0c0f4f002000c0003c003c400c2
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 8256749197
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000cfc023cc0800030c0f43c3d000c0003c003c4f002
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c00c3f030c300f00c0fc3030300fcc033f00cf303
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 10835948817
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc0033c00cf002000c000f10c0f4000e
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 21056748837
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f3c00bc0033c00c00f1000c0000c00330303d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 21056748977
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f000cfc0200c08f3020c0f43c3d000c000cc003c4f002
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc00c3f030c303f00c0fc3030300fcc033f00cf303
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 21056748997
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000cfc023cc0800030c0f43c3d000c000cc003c4f002
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3cc0fc0c30c0fc03030300fcc033f00fc303
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 21056749057
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ffc0033c00c303d000c000fc003c4f002
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 21056749097
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ffc0033c00c303d000c000fc003c4f002
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 21056749197
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000cfc023fc0800030c0f43c3d000c000fc003c4f002
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc03c3f0f0c303f03c0fcf030300fcc033f00cff03
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 23635948817
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03f0c0ffc0033c30800ce3c00c303d0ccf400f1000c00330033c4f002
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 723949137
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4333c033f003f0000c330303c3c3c03c
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ccf0ce3f338f0020c0f7c0fd0cff7300e
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0x3c3f00), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 755948877
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f1cf30fcc3333ccc0f33fcc
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0200fb3fd3ff7ffd33f7cfd30f40fdc3f43fd
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cc3fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 755948937
noncomputable def c38tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0333ff0f00333cf03fcc330f0ccfc0f3303f0c33330030c00030cc0c0f030cf0c33f30
noncomputable def c38tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3333ccf3f333cccf33303cccf0f3030cccfc33c0ccccc333c0c00c33c30cf3c3330cc
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248844) c38tll c38tlr
noncomputable def c38trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0f8f03ecf0f8ff023f008f302cc0fbcffd0f3f7c3fd0c3f4303d0f0f7c0fdf33f4f002
noncomputable def c38trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff3f33cfc3f3f3ccfcc33f0ccfc0f3cfffb3cfeccff8ff3e3ccfb3f3ecc3fbc033
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c38t⟩
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tll.values = true := by
  decide +kernel
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlr.values = true := by
  decide +kernel
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248844) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trl.values = true := by
  decide +kernel
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trr.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 755948957
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc70cc00c0c300330331
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f7c0230fbc3d33c7cf130f40fd
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 755948977
noncomputable def c40tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c330f03c3c33330000c33030cf0c33f30
noncomputable def c40tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0333330ccfc33300c3f3c333f0cffc33c0c
noncomputable def c40tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c40tlll c40tllr
noncomputable def c40tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3033ccccf333ccccc333cccc0f333c3cc
noncomputable def c40tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f430fdf33f43c3d003c403f10c0f7c0fd
noncomputable def c40tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c40tlrl c40tlrr
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c40tll c40tlr
noncomputable def c40trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f8ff02f00f8fc020cff7cffd3c008f302
noncomputable def c40trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfb333e3ccf8033ef30fb3c3e3f0fbc33e
noncomputable def c40trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c40trll c40trlr
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcfccf3f0fcfcf33f30cfc333f03cf3ffe3f3fb33fe3c3fb3f3e3fcfb30fecf3fbc033
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c40t⟩
theorem c40tlll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlll.values = true := by
  decide +kernel
theorem c40tllr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tllr.values = true := by
  decide +kernel
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c40tlll c40tllr (by decide +kernel) c40tlll_closed c40tllr_closed
theorem c40tlrl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlrl.values = true := by
  decide +kernel
theorem c40tlrr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlrr.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c40tlrl c40tlrr (by decide +kernel) c40tlrl_closed c40tlrr_closed
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trll.values = true := by
  decide +kernel
theorem c40trlr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trlr.values = true := by
  decide +kernel
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c40trll c40trlr (by decide +kernel) c40trll_closed c40trlr_closed
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 755949137
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcffc00fcc3f33f000c0c300fc0ff0
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7ffc0ff33fc3ff00f1
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fdffc4c3d03f4cfd
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfef008c3ef0fbcfe
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 755949157
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f1fff00f10fc73fcf3f03fcc3f003030c00fc33f0ffc
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff8cfe30fbc3ef3fbffdcff4ffdf3f40fdc3f4cfd0ff7c02
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 3322348817
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f4c02c3c403d00c0c3003c4c3d
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3fb033033cc3ecf08fc2ff080fe
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 4602348817
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3083c2000bc020308c3d03f40f100c0c30c3c70fd
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c033c0cc00f30f80fe3f0bfc200fb0fe
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 5882348817
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0fdf0083c2c3c4c3d00c0c3003c40fd
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033f0feff08c3e03f8033
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 8442348817
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad9e17540558000302000a0001634ab30003da5000adc562b4055e1b8af00000000ca040003678a98000000006016648000180015606e2b600004f15281
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aec003713cabe370dc4f2acc00367b8ab30000483000d86cf0fc05881b86d6016386e1b5805581b3b1a59b60001a3800061b3796000adc36718055e1b3e62
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57078530) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd9e30dc01b8c366dc340068000), (unpackWindows 4 3 5 0x15655980028000), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57078530) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 9722348817
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dc3c4cf1f3c4f31fcc433100c0c30ccc40f1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03fb0fec0ccfc2ff083c2c3f7c02cf08c3e
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 16122348817
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdf00b0f100c0c3003c4c3d
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc0fe3f0bfc230fb0fe
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 17402348817
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdf00b0f100c0c3003c4c3d
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc0fe3f0bfc230fb0fe
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 18682348817
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f40fdc3f40f100c0c30f0c30f1
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0f8fc2f0083c2cf0bfc2
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffffb033f0cf3fe33fbcfe0ff8ffe
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 21242348817
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1cfc0ff000c0c300fc3ff0
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fdffc4c3d03f4cfd
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3e03fb0fe3f0bfc2f0083c2cf08c3e
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb033
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 22522348817
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bffdf00bcfd03f70fd33f4ffd
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fb0fe33fbc3e3f0bfc230f80fe
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff033cff8ffefff80ff
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 9725548817
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c0c300cc4f31
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30fb033033f0fd30f7c3d03f7c02
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 22525548817
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f7ff1cfc4ff1c3c403030c00f10fc4c3d
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff0333ffbffe33fbc0230fbc3ef3f80ff
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 23805548817
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fffc2cf08fc230fbc0203f70fdc3c403030c00f130f43c2
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1027948837
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033333bccefff73fd3ff7c0230f40f1c3c7cf000c0cf0c0303fd
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1027948857
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c700c00c0cf0f3c0031
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef33bffd0ff73fd3ff7c02
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1027948877
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1f3c70f133c43f1c030cf0f3c00f000c3030c3c00f1
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033333bc02f03bccefff73fd3ff7cfdf0f4cfd0ff4002
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1027948897
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1f3c70f133c43f1c030cf0f3c00f000c3030c3c00f1
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033333bc02f03bcce3ff43fdcff4cfd30f7c3df3f7ffd
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1027948937
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d03c4cf1f3c4cf0f3c0c3000c3030f0c300c
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0ccc0ef038cce3ff7ffd33f7cfd0ff7c02
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1027948957
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033333bccefff43fd3ff7c0203c4c31f0c7cf000c0cf0c030c3d
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1027948977
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b033f00bffd3008cce0ff40f130f7cf000c0cf0c030ffd
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1027949037
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f40f1c3c4cf133c3cf000c303030c303c
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0cfc023038ccecff4ffd03f70fd0ff7ffd
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1027949057
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703c00c0cf0f3c0c31
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef33bffd0ff73fd3ff7c02
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1027949077
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccccef338c023ff7ffdf0083fdc3c4c3dc0f003033c3cf003c73fd
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1027949137
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0cfc023ff7ffd33380f130f7cf000c0cf0c0f03fd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1027949157
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccccef33bffd0ff4ffdf008c3d33c7cf1c0f003033c3cf003c7c3d
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1031148817
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccccef338c023ff7ffdf0083fdc0f4c3d03c403033c3cf0c3c73fd
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 1034348817
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d33f4ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0ccccec03bc0ef338002c008ffd0ff73fdfff7c02
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 2317548817
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33b033f008ffdfff4cce0ff70f130f7cf000c0cf003c73fd
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 15117548817
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7cf000c0c3033c00f1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0cfc02cff4ffdfff4c0e
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1043948837
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf1fc3030c3c300f13030cf0f3c00f000c3030c3c3c0c
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b033f03bffdf008cce0ff4cfdf3f4c3d3fc7ff1f0f4ffd
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1043948857
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13c33f0c03c430c00c0cf0f3c330c
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef33bffd0ff73fd3ff7c02
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1043948897
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4c3dfc3030c3c300f13030ff0ffc3cf000c0cf00fc3c0c
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cffcec0cf0f3f33bc0e333bffd0ff4ffdf008fce
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1043948937
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff4f0020f0f400f10c0f433fd0cc30fff003030fcf0000c0f0f03cfc03f0c
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03cfc333f3ccfccf3f00ccf3ce3ff38f0ce3cc08ff023f33bcc33
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1043948957
noncomputable def c76tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33f30c03c30330c3c033f00c3cc30fff0fcfc03ff00cfc000303c3c3f0f03cfc3fff0
noncomputable def c76tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc3d0f0f4fc3dfc0f4303d3c0f40c3d3cfc400f13c3c43331ffc300c310fcc4fff1
noncomputable def c76tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c76tll c76tlr
noncomputable def c76trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff020fc08ff023cc0bf0020cc0bf302ffff43ffd3fff7f3fd0cff4f3fd03ff4f002
noncomputable def c76trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff3f0fcccff3f03cfc033303ccc3f33ff3bf3ce0ff3833ce3c33bf0ce3cf3bffce
noncomputable def c76tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c76trl c76trr
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c76t⟩
theorem c76tll_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tll.values = true := by
  decide +kernel
theorem c76tlr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tlr.values = true := by
  decide +kernel
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c76tll c76tlr (by decide +kernel) c76tll_closed c76tlr_closed
theorem c76trl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trl.values = true := by
  decide +kernel
theorem c76trr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trr.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c76trl c76trr (by decide +kernel) c76trl_closed c76trr_closed
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1043948977
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c008fc020cff4303d0f0f43ffd0fc30fff00cc30fcf0000c0f0f03cfc000f1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03cfc333f3ccfccf3f00ccf3ce3ff38f0ce3fc080c0e3f33bcc33
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1043949037
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033333bccefff43fd3ff7c0203c4f3cfcf3cf000c0cf00cf0c3d
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1043949057
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1fcf00f133c433c00c0cf0f3c0f3c
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef33bffdf0f43fd3ff7c02
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1043949137
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccef00ccf0020c0f433fd3c3380cfc003c403f0000c0f0f00ccf00ff1
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1043949157
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0083ffd3c0080cfd0c0f43c3d0cff43f3c030f0333c3cfc000303c3c0fcf03ffc000f1
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff3f33cfc3f3f3ccfcc33f0ccfc0f33ff38fcce3cf383f0e3fc08330e3c33bc033
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 2327148817
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3d03c70f100c0cf0f3c0c3d
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b033f008cc2cff4ffdfff7cc2
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 15127148817
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40fdccf4c3d0cf4f3d00f40f1c3c4cf000c0c30f3c303d
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcccef308c0ef338c02f008ffd0ff73fdfff4cc2
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 1050348817
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f400f100fc4303d3f3c0f3f0000c000f03c3c0fff0
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038f3023fc08000e00008f0020f3f433fd0fff4fc02
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf38ff0e3c338fcce0cc38f30e030383c0e3f0383f0e
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcfc0f3f33cfc3f3f30cfc333000cfc033030cfcf33
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 2333548817
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d3fc7cf10fc7ff103c4cf0f3c00f000c3030c3c0cf1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03f033303c30f333bc02f038ffdf3f43fdfff7cce
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 4893548817
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cf000c00f0c3c3cf0
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfd3fc7ff130f7cfd
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bc0e33380c2000b002f00b0c2
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0fc0cc00f303c30f
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 11293548817
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33f40f10fc4c3df3c0ff000c00f033c3ff0
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bf02f30bfc2300bc023ff7ffd0008f02
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3cc033c0cc333f338fcef03bf0e333bfce
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cf0ffc3f0cff03c30f003f00f303f30f
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 12573548817
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f400f100fc4303d3f3c0f3f0000c000f03c3c0fff0
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0e3cc08ff023c038f0020f3f433fd0fff4fc02
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ccfc033f30cfc3333cf38ffce3fc38f0ce3f3380033
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0303c3c0f0cc3c000ff33cfc3f3f3fcc300f
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 15133548817
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff33bc02333b0333ff4c3d0ff7cf000c0cf003c7ffd
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 24093548817
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf40f10fc4c3df3c0ff000c00f033c3ff0
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff08cc2f308fc2f00bf020ff4ffdfff40c2
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0330ccf333f338fcefc380ce333bfce
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcff0fff0fc33f00ff03f30ff33f
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 25373548817
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0020c0f433fd0fff400f1000c0f0f003fc00ff1
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f0fcffc0333f338f3ce3ff3803f3
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 1059948837
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7cf000c303033c3c0c
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbffdf0f43fd3ff7c02
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1059948857
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c7c0c00c0cf0f3c3031
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbffd0ff73fd3ff7c02
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1059948877
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc4cf0f3c00f000c3c30c3c3c0c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccfef00bc3ef3f8ffdfff43fd33f7cfdcff7002
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1059948897
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc023ff7ffd33f80f130f7cf000c0cf0f0303fd
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1059948937
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfefff43fd3ff7c0203c4c0cf033cf000c0cf00030c3d
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1059948957
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f008ffdfff4cfef0f40f130f7cf000c0cf0f0303fd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1059948977
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c4c3d33f7cf000c3c3033c3c0c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8c3e3ff7ffdf00bc3e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1059949037
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f130f7cf000c3c3033c3c3c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbc020ff4ffdfff7c3e
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1059949057
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f008ffdfff4cfe30f7c3103c7cf000c0cf0f0f03fd
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1059949077
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc023ff7ffd33f80f130f7cf000c0cf0f0f03fd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1059949137
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff03f0f0f0cf000c3c30f3c0cfc
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03333fbcfe3ffbffdf0083fd33f7cfd3ff7c3e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1059949157
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f130f7cf000c3c3033c3c3c
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbc020ff4ffdfff7c3e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1059949177
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc023ff7ffd33f80f130f7cf000c0cf0f0f03fd
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1063148817
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc023ff7ffd33f8c3df0f7cf000c0cf003c43fd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1066348817
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc3efff7c0233f8c3d0ff7cf000c0cf003c4ffd
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 2349548817
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cf1f3c7cf000c303033c00f1
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfec0cfc020ff4ffdfff4cfe
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 3629548817
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f1c3c703100c0cf0f3c0c31
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfec0cfc02cff4ffdfff4cfe
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 6189548817
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f03ccfefff7c02f3f8c3d0ff7cf000c0cf003c4ffd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 10029548817
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc0f33fbffdf00bcfe0ff4c3df0f7cf000c0cf003c4ffd
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 16429548817
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc3f33fbffdf00bcfe0ff40f130f7cf000c0cf0f0c4ffd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 17709548817
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f0fccfefff7c02f3f8c3d0ff7cf000c0cf003c4ffd
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 24109548817
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f0fccfefff7c02f3f8c3d0ff7cf000c0cf003c4ffd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 25389548817
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff8fffe0fff4f0023c3f80ff10c0f40ff0000c0f0f0003c433fd
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33ff03fcff03f3c3fcf3ff
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1075948837
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fcc00300cc00c0cf0f3c30cc
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc0233fbcfecff4ffdc3c4c3d0ff7ffd
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1075948857
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c403d3f33fcc03c70cc0f33cf000c0cf003333cc
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb033f008c3e33f8ffdfff43fd03f70fdcff4c02
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1075948877
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd0fc4c3dff303cc3f300f13330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb033cffbcfe0ff8ffec3fbc3e03fbc023ff7ffdc0f8cfe
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1075948937
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f433fd0ff3000f10c0f4fff003c30f0f0000c00c303f3c033cc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fcfcff3f00cfcc33f3cccfcfe3cff8ff023c008fc023c3f8fffe
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1075948977
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400f100fc4303d0c3303ccc000c0f0f0033c033cc
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccff3e3c3f8fcfe00cf8f33e0cff4f0023c0f80f3e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1075949037
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3e33fbcfe3ff7ffd33f7cfd0ff7c02
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1075949057
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffcfff00f133f3cfc00c0cf0f3c03fc
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3e33fbcfe3ff7ffd33f7cfd0ff7c02
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1075949077
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfefff43fd3ff7c0203c4ffcfff3cf000c0cf00ff0c3d
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1075949137
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffc0fc0cfc00c0cf0f3c3cfc
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cccfef3f8ffefff7c0233f43fd3ff7c3e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1075949157
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff00f133f3cfc00c0cf0f3c03fc
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffef00bc3e0ff4ffdfff4cfe
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1075949177
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00cc0ffe3fff8f0fe0fff4f0023cff8303d003c40ff10cff000303c3c00ff00fff033fd
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1079148817
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb033fff7c0233f8c3d0ff7cf000c0cf003c4ffd
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 12602348817
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f08f03e0f3f433fd3c00803f10c0f40cf0000c0f0f0003c430fd
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c0ffef00cc0f333f3f803fe0c3f8f0fe0f3f833fe
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163
