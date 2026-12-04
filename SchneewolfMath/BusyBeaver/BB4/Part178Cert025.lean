import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2178M : Machine 4 := unpackMachine4 25068949277
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff83fecff8c3ef3f703ec3fb0f1ff300f1f330030f0c0ccc3f30cfd
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ff30fcff3ffcc3f330cfc33cfcc0ff
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 25068949337
noncomputable def c2179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3033cf000c3c30fcc3ff0
noncomputable def c2179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7fcc03c7ccc3c33f0c3330fcc
noncomputable def c2179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2179tll c2179tlr
noncomputable def c2179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8f3e3ff7ffd30f83fe
noncomputable def c2179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3cc3f3ffcfcff
noncomputable def c2179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2179trl c2179trr
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179tll_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tll.values = true := by
  decide +kernel
theorem c2179tlr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tlr.values = true := by
  decide +kernel
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2179tll c2179tlr (by decide +kernel) c2179tll_closed c2179tlr_closed
theorem c2179trl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trl.values = true := by
  decide +kernel
theorem c2179trr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trr.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2179trl c2179trr (by decide +kernel) c2179trl_closed c2179trr_closed
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 25068949377
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf8f3e30f8cfdf3f7c3eff33ccc3f33c0c00c3c3033300f1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffff333fc3ff0fcccf3f3cfffe0ff8ffef0ccff3
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 25068949397
noncomputable def c2181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3ff7ffd30f8cfd3f33fcc03c7cfd
noncomputable def c2181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2181tll c2181tlr
noncomputable def c2181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3f3ffcc03ffccc0f33ffbffef0cfcf3
noncomputable def c2181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c2181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2181trl c2181trr
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181tll_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tll.values = true := by
  decide +kernel
theorem c2181tlr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tlr.values = true := by
  decide +kernel
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2181tll c2181tlr (by decide +kernel) c2181tll_closed c2181tlr_closed
theorem c2181trl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181trl.values = true := by
  decide +kernel
theorem c2181trr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181trr.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2181trl c2181trr (by decide +kernel) c2181trl_closed c2181trr_closed
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 25068949437
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc3f30ff8ffefff8cff
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 25068949457
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e33f8cfdf3f7ffd3ff00f100c3c3033f3c3d
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 25068949477
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbcfd30fbc3e3ff00f100c3c3033f0cfd
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f3ffbffef0cccff
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 25068949497
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30f8ffc00c3c3033f00f1
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 25068949537
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30f80f10fc4cfd33f03fc00c3c300fc0ffc
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 25068949577
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30f8ffc00c3c3033f00f1
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc330fcfcff
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 25068949597
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30f8ffc00c3c3033f00f1
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc330fcfcff
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 2028957277
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fc3330f8c330f3fcfdc3c4cfdc330030f0c00cc03c403e
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 2028957477
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cc3ef0cf3cf33f40f1c3c40fc00c3c30c3f3cfd
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 3308957237
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c3c30c0300f1
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff330fbc330fcfff3
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 3308957277
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0f80fdc3f4cfdf3300f100c3c3033330f1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff330cfc330fcfff3
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 3308957337
noncomputable def c2193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3033cf000c3c30fcc3ff0
noncomputable def c2193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7fcc03c7ccc3c33f0c3330fcc
noncomputable def c2193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2193tll c2193tlr
noncomputable def c2193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbffd30fb3fd33f7cfd0ff4ffd
noncomputable def c2193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff3fccfcf30fcfff3
noncomputable def c2193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2193trl c2193trr
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2193t⟩
theorem c2193tll_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tll.values = true := by
  decide +kernel
theorem c2193tlr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tlr.values = true := by
  decide +kernel
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2193tll c2193tlr (by decide +kernel) c2193tll_closed c2193tlr_closed
theorem c2193trl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193trl.values = true := by
  decide +kernel
theorem c2193trr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193trr.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2193trl c2193trr (by decide +kernel) c2193trl_closed c2193trr_closed
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 3308957397
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc33c3f4cfdf3f40f1c3c4ccc00c3c30f3300fd
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f0f3f3cf0c3f30fcfccff3ffccf0f
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 3308957477
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f7cfc00c3c3033f00f1
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff3f0fbc330fcfff3
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 3308957537
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f400f103fc4fffc03ff03ffcffff0f3fcfc3f033fcfc0f00030fc0c00ff03c3f3f3fc
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3c33cf3cf3cfff30cfccf3f33c33cf0330cff83ffef3ff7c0fd3c3f7c3fd0c0f8f0f3
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 4589117217
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc0fc3fbc330f3cc3ef3f7002c3c4030f0c00f133f40fe
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 4589277217
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c4cfdf3f703100c3c3000c40f1
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3330f80fec3f8c0f
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 4589437217
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00bcfd000b0f100c3c3003c4cfd
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0f03fb0fef0cc3cf
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 4590077217
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03ec008cfdf3f7c0230f40f1c3c4c3100c3c30f0c7c3d
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cc0f033cc3303fb0fef0cf0cf
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 4590237217
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb002300bc02c3c4cfd00c3c3003c7cfd
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30cfc33f0f80fec3f8c0f
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 4590397217
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdc00b0f100c3c3003c4cfd
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0fc3f8c33f0cc3cf
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 4590877217
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3330f80fec3f8c0f
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 4591037217
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f703230cb0f100c3c3003c4cfd
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0f03fb0fef0cc3cf
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 4591197217
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdc0cb0f100c3c3003c4cfd
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0fc3f8c33f0cc3cf
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 4591677217
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f3c4cfdf3f70f100c3c3003c4cf1
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc33f0f80fec3f8c0f
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 4591837217
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec3fb03e33cbcf230f8cfdf3f40f100c3c30c3c7032
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fc33303fffecff8ffe30ccccf
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 5868957277
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30f8cfd03f70fdf3f7ccc03c7c3000c0c3033330f1
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cff3ffcc3f330cfc33cfcc00f
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 5868957457
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f803333f40fdc3f7cfdc3c7cfc03c7c3000c0c3033f3c3d
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03cff30fcf3f3ffcf0cf
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 5868957477
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f8cfd03f70fdf3f7cfc03c7c3000c0c3033f30f1
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f3f0cc3f33fcc0cf
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 9708957237
noncomputable def c2211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc0cff0333c3fcf030fc3ff30303c3fc30000c3f030fccc3f0f0
noncomputable def c2211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcf4f0fd00cf4f33d03cf43ff13c0f400f10cc303f0c0cfc4fc3d
noncomputable def c2211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2211tll c2211tlr
noncomputable def c2211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccff333fff8f0333f0ccf0fe3f3f8303e3cff4fffd0f0f8f3fe
noncomputable def c2211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3fffcfff33c33cffcf3c30cffc33ff30ffc03ffc0fffc3c3ccf
noncomputable def c2211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c2211trl c2211trr
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2211t⟩
theorem c2211tll_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tll.values = true := by
  decide +kernel
theorem c2211tlr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tlr.values = true := by
  decide +kernel
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2211tll c2211tlr (by decide +kernel) c2211tll_closed c2211tlr_closed
theorem c2211trl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211trl.values = true := by
  decide +kernel
theorem c2211trr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211trr.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c2211trl c2211trr (by decide +kernel) c2211trl_closed c2211trr_closed
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 9708957337
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf40c0c0fc3000f1ffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cff33033cc33cf0f0f8f0333f3f4fffd0c0f8fc33
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 9708957357
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf40c3d0f0303f0c003c7f3f0fffc3fc30000c3f030ffcc0300c
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf3fccc00f3033cc3c3e3c0ccfffd3c3f4fcfd0c0f8fc33
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 9708957557
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3d0cff03ffc003c430fc000c3f0300fcf03cfc
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf033cc03f303fcc303e033f403fd03ff4f033
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 9708957577
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcfd03cf4f0fd000f43f3c003c40c3d0c0f3f3f0fffc3fc30000c3f030ffcc03c3c
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0f03c0cf30c03c3f0f3fcccf0333f0cc00fe0c0f83c3e033f800f3
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 2) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 2) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 2) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 10988957237
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400f1f03c7c00c000c30030fc0c0f0cc
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f33f30cf3cf033cc0f80f3ef3cf833f3
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 10988957337
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff30fccc3cf303f0c03030330c3c333f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0ffcc33cf3fcccfc333cccc33f303cf8303e0f0f8f3fd3c3f4fcfd3fff4f033
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 10988957377
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfbf33efc0f8303e3c0f8333e3c3f7f0cc003c7f00c000c3f0303c333f0fd
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3ff3f30cfccf3f30cf3ff0333c3cfff3e0fcf8ff3e3c0cff0f3
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 10988957437
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf8f0fdfc3f4303e3c3f3f0fc000c3f030fc0f000f1
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cffcfcc33cf3cf3c33f33fcfbff3e3c0ccf3f3
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 10988957477
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfbf0fd0c0fbf03efc3f000f1000c3f0303c3f0f0fd
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3ff3f30cf3cf3cffc0cc33f33fcfbff3e3c0ccf3f3
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 10988957497
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e03cfbf0fd0c0f8f03efc3f000f1000c3f0303c3f0f0fd
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3ff3f3fc03c33cffc0cc33f33fcfbff3e3c0ccf3f3
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 10988957537
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f400f103fc4fffc03ff03ffcffff0f3fcfc3f033fcfc0f00030fc0c00ff03c3f3f3fc
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf0cf3cf3cf3ffccf3f30ffccf0cf3c3cc3ffe3c0cc3f3e0ccf80f3e0cff833f3
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 10988957577
noncomputable def c2223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e003c4f0fdfc3f4f0fc000c3f030fc0f3f0fc
noncomputable def c2223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf83f3e3fcfbf33efc0f8333e3ccf80f3e
noncomputable def c2223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2223tll c2223tlr
noncomputable def c2223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cff0333c3cff3fefc3f833fe3cff8f033
noncomputable def c2223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3cf0cf3cfcff3f3fc03ff0cf
noncomputable def c2223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2223trl c2223trr
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2223t⟩
theorem c2223tll_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tll.values = true := by
  decide +kernel
theorem c2223tlr_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tlr.values = true := by
  decide +kernel
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2223tll c2223tlr (by decide +kernel) c2223tll_closed c2223tlr_closed
theorem c2223trl_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223trl.values = true := by
  decide +kernel
theorem c2223trr_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223trr.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2223trl c2223trr (by decide +kernel) c2223trl_closed c2223trr_closed
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 10988957597
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c0f3e3c0cc33f3003c4f0fd000c3f0303c3f0303e
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 12268957257
noncomputable def c2225tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x7b773aee800000000032810000700f36ec0000071e6dd96400007ee75d964000efb773a92401def00196ec000000000001800156700000180000ef00f3692401def65996ec0
noncomputable def c2225tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3be5f00003ae6000f200f364f5000f2b773a4f5000050000058e000efb32ddcbd01df200079fd9000001e6ddc9d00000ee75dc9d000ef032ddcbd01df265bb9fe9
noncomputable def c2225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 734439423133) c2225tll c2225tlr
noncomputable def c2225trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x500079b2f0000765bb9d3f7cbf50000060f0000000f3681700000b773ad1f00000cdbb938300000cebb93833be5fb32ddae6000ab00000383000001e6d038300000ee75a383
noncomputable def c2225trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1df26599687f7cbf5001966777cbf56599667701df20019687f3be5f0000cb573be5f032ccb5700007ee7497cb000ef032d07cb000efb32d07cb3be5fb32ccb57
noncomputable def c2225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30575204299) c2225trl c2225trr
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1053740214639334) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xee75d1e6ddb32dd032ddb773a65bb90007900f366599600196b32cc032cc0000c0000300000), (unpackWindows 7 4 5 0x3be5f01df2000ef000ab000070000500000), c2225t⟩
theorem c2225tll_closed : every (GhostNGram.checkLocal c2225M c2225S 3) c2225tll.values = true := by
  decide +kernel
theorem c2225tlr_closed : every (GhostNGram.checkLocal c2225M c2225S 3) c2225tlr.values = true := by
  decide +kernel
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 3) c2225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 734439423133) c2225tll c2225tlr (by decide +kernel) c2225tll_closed c2225tlr_closed
theorem c2225trl_closed : every (GhostNGram.checkLocal c2225M c2225S 3) c2225trl.values = true := by
  decide +kernel
theorem c2225trr_closed : every (GhostNGram.checkLocal c2225M c2225S 3) c2225trr.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 3) c2225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30575204299) c2225trl c2225trr (by decide +kernel) c2225trl_closed c2225trr_closed
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 3) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1053740214639334) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 12268957277
noncomputable def c2226tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x758075cc801d70cc3320075d730cc801d76cc33200038eb2cb000000000600a938000180724e00006000758070cc8
noncomputable def c2226tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf5cd7360003e6b9754000f0cd7360003d65975401d79adb3213b5e6b6cc87276000dd500038eb9754
noncomputable def c2226tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1354391575752) c2226tlll c2226tllr
noncomputable def c2226tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38eb9aad00019ae6a740038e19aad000f9866ab76e48003a9d0000000ca040548003a9d3b92000ea740005659a9d
noncomputable def c2226tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dd5cd539807700754e601dd0cd53993b7000048e000f5b66ab5c9dd6d9aad000a00012380770eb24e6
noncomputable def c2226tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1966439373485) c2226tlrl c2226tlrr
noncomputable def c2226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1035164888) c2226tll c2226tlr
noncomputable def c2226trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5735b1f00019ad8e0c0000eb261700010cd6c7c0004b3538301520000e0f6e4800038300015930e0c0005735383
noncomputable def c2226trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dd9ada49c07700759274edc01d649c0775b3092701dc01c249c077433092701dd5cc249c0028075927
noncomputable def c2226trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95640351) c2226trll c2226trlr
noncomputable def c2226trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b92000e15dc9dd6d25bb3b9201d772dc9d8eb25bb000e38496ec003e6125bb000e3ac96ec003d6d25bb
noncomputable def c2226trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb936cd6dbf6e4d735b6f3b936cd6dbcee4d6d98573b93986615cee48eb98573b939ae615cee4d735b6f
noncomputable def c2226trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023424960599) c2226trrl c2226trrr
noncomputable def c2226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1354901448999) c2226trl c2226trr
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32039458022) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2b6ce6b91d73596730c8e19cd6d6cd6b9ac33500ea3acad985730866001c00018000), (unpackWindows 9 3 5 0x393b4edc03bb6e49dc90152001c0028000), c2226t⟩
theorem c2226tlll_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tlll.values = true := by
  decide +kernel
theorem c2226tllr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tllr.values = true := by
  decide +kernel
theorem c2226tll_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1354391575752) c2226tlll c2226tllr (by decide +kernel) c2226tlll_closed c2226tllr_closed
theorem c2226tlrl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tlrl.values = true := by
  decide +kernel
theorem c2226tlrr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tlrr.values = true := by
  decide +kernel
theorem c2226tlr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1966439373485) c2226tlrl c2226tlrr (by decide +kernel) c2226tlrl_closed c2226tlrr_closed
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1035164888) c2226tll c2226tlr (by decide +kernel) c2226tll_closed c2226tlr_closed
theorem c2226trll_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226trll.values = true := by
  decide +kernel
theorem c2226trlr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226trlr.values = true := by
  decide +kernel
theorem c2226trl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95640351) c2226trll c2226trlr (by decide +kernel) c2226trll_closed c2226trlr_closed
theorem c2226trrl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226trrl.values = true := by
  decide +kernel
theorem c2226trrr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226trrr.values = true := by
  decide +kernel
theorem c2226trr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023424960599) c2226trrl c2226trrr (by decide +kernel) c2226trrl_closed c2226trrr_closed
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1354901448999) c2226trl c2226trr (by decide +kernel) c2226trl_closed c2226trr_closed
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32039458022) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 12268957457
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf400f13c0f4f33d0fcc030fc000c3f0300ccc03cfc
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c0f0f0c33c3ccf030cc03f3033f4303e3c0cc030f
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 12268957477
noncomputable def c2228tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x71ce177cc000071ce0abd0000079c1577cc3bd399c154bc03bd39000037cc00007a41577cc3bd39bcef3bc03bd3900073bc03bd391cef3bc0cbd2700000180000000000018001527000001800000700e70bb03bd39552f3bc0
noncomputable def c2228tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x7a72f0000048e000ef1ce0a4de01de982a979e501de99de779e501de9a5e779e5000050000048e000001ce1799d000009c15799d00000a415799d000a90000399d000075520abd000000000032814e5e90000399d01de900e779e5
noncomputable def c2228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33233611728) c2228tll c2228tlr
noncomputable def c2228trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5000738277a72f0007382700000bce0aa1f00000a41543830000000e70617000005520aa1f000009c2f3383000001ce0c3830000082af3383000a900000383000ef5520a4de000ef00e704de4e5e900000383000009c154383
noncomputable def c2228trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1de900073cc301de91ce0aa6700007a5e7053f3bd3900e7053f000079de7053f0000782a9053f01de99de70cab01de9a5e70cab000ef9c154827000efbcef3827000ef552f382701de900e70cab01de982a90cab
noncomputable def c2228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1026982623271) c2228trl c2228trr
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1029666022622) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 4 5 0x82a97a5e779de7700e771ce17a41579c1579c154552f3bcef31cef30007382a90a5e709de7000e705520abce0a1ce0a0000300000), (unpackWindows 9 4 5 0x3bd397a72f000ef4e5e901de9000a9000070000500000), c2228t⟩
theorem c2228tll_closed : every (GhostNGram.checkLocal c2228M c2228S 3) c2228tll.values = true := by
  decide +kernel
theorem c2228tlr_closed : every (GhostNGram.checkLocal c2228M c2228S 3) c2228tlr.values = true := by
  decide +kernel
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 3) c2228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33233611728) c2228tll c2228tlr (by decide +kernel) c2228tll_closed c2228tlr_closed
theorem c2228trl_closed : every (GhostNGram.checkLocal c2228M c2228S 3) c2228trl.values = true := by
  decide +kernel
theorem c2228trr_closed : every (GhostNGram.checkLocal c2228M c2228S 3) c2228trr.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 3) c2228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1026982623271) c2228trl c2228trr (by decide +kernel) c2228trl_closed c2228trr_closed
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 3) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1029666022622) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 14828957277
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffc3330f8c330fffcfdc3c4cfdf330030f0c0ccc03c703e
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 14828957477
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3330fbc3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 16108957217
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc330ffcfff33f7cfd00c3c3003c4c3e
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 17389117217
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3c4cfdf3f40f100c3030f0c0cf1
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc33f0f8cfef3fbc3f
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 17389277217
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233f7cfd30080f100c3c30c0c70f1
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3f33fbcfef0cc3ff
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 17389437217
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3f4002c00b0f100c3c3003c4cfd
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3f33fbcfef0cc3ff
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 17390077217
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcfdf008c3e30f7c3d00c3c3003c4cfd
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3fbc33f0fccff
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 17390237217
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3f30fbcfdf0080f100c3c3033f7c3e
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 17390397217
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffcfef0cfc3f30fbcfdf0080f100c3c3033f4cfe
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 17390717217
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 17390877217
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3ff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 17391037217
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 17391197217
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 17391677217
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 17391837217
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 17391997217
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230f8cfd00c3c3003c7cfd
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 18668957217
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd30f80f100c3c3033f7c33
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 21228957277
noncomputable def c2246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc330cccf330ff0ffc03f000c3c30cfc00cc
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd33f7cfd0ff73f13fc70f1ff300f10fc7ff1
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2246tll c2246tlr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8c330ffb3fe3ffb0fe33f8c3e00fb03e03fbcfe
noncomputable def c2246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcc3ff0fcff30fcf3f3ffcccff
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2246t⟩
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tll.values = true := by
  decide +kernel
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tlr.values = true := by
  decide +kernel
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trl.values = true := by
  decide +kernel
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trr.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 21228957457
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdfff00f10fc7cfc0ff03f000c3c3033f0ffc
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffef0ccc3e3ff7ffd33fbc3f
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 21228957477
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc7cfc0ff03f000c3c3033f0ffc
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3ff3fc3ff3ffbffef0f8cfef3fbc33
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 22508957277
noncomputable def c2249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1f330fcc00c3c303333fcc
noncomputable def c2249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3fd3ff7ffd33f7cfdffc40fdc3f43fd
noncomputable def c2249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2249tll c2249tlr
noncomputable def c2249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0cc3f3cff8ffec3f8cfef3fbffe
noncomputable def c2249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffccc3ff0ffcff
noncomputable def c2249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2249trl c2249trr
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2249t⟩
theorem c2249tll_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tll.values = true := by
  decide +kernel
theorem c2249tlr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tlr.values = true := by
  decide +kernel
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2249tll c2249tlr (by decide +kernel) c2249tll_closed c2249tlr_closed
theorem c2249trl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249trl.values = true := by
  decide +kernel
theorem c2249trr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249trr.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2249trl c2249trr (by decide +kernel) c2249trl_closed c2249trr_closed
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 22508957457
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfd3ff00f100c3c3033f03f1
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f330f8cfe3ffbc3f
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 22508957477
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c3ef3f43fd3ff40f10fc4cfc00c3c303ff0cfd
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3ff3fc3fffffbc3333fbcfe3ff83f3
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 23788957217
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc0ffe3c0ccf0fd000c3f030003c4303e
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 25068957277
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb3fec0f8cfdf3f4c3e03c4fccff30ccc00c3c30f3330f1
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc3fccffcfffff330ff3f3f0cc3f33fcc0ff
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 25068957457
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4ffc00c3c3033f00f1
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30fbc330fcfcff
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 25068957477
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33f7cfd30f8ffc00c3c3033f00f1
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 813813277
noncomputable def c2256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033f30303033000c0c30f0c0f30
noncomputable def c2256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37cf1f037f313c33f0cf0c40f1
noncomputable def c2256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2256tll c2256tlr
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccf3e30fbc3efcfb0c2fc080c2f008ccdf337002cc0bcc2
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tll_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tll.values = true := by
  decide +kernel
theorem c2256tlr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tlr.values = true := by
  decide +kernel
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2256tll c2256tlr (by decide +kernel) c2256tll_closed c2256tlr_closed
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 813821277
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c3000c3033c0c0cc0f3000c0c30f0c3f30
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c3400d3037c0dfcc40f100c7c310cc7cf1
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bc020c0b302000b0020334ccdf334c02
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3ef0cff3330fbc3ec308cc2f308f3e
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 813829277
noncomputable def c2258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf030f3000c0c30f0c3f30
noncomputable def c2258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337f0d0337cf1f0c7f3103c7c0d
noncomputable def c2258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2258tll c2258tlr
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3333cff3e0cf8f3ef0ccc3ec30bcc2cc0b002f008302fc0bc3e
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tll_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tll.values = true := by
  decide +kernel
theorem c2258tlr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tlr.values = true := by
  decide +kernel
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2258tll c2258tlr (by decide +kernel) c2258tll_closed c2258tlr_closed
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 813765337
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303c7c0230fbc0c00c000c3033c31
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 813813357
noncomputable def c2260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc333008c0df037c0203c4031f0c4c0c00c000cf03000d
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2260t⟩
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  decide +kernel
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 813829357
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300f8002f008c3e30340f10037c0c00c0c0cf0c7c0d
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 813765377
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc03e30fbc3ef0c40f100c0c0cf033c02
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 8493765397
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0ccc3e00cc00f03c4c31f0c4c0c00c000cf033c02
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 11053765397
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f30ccc3ef0fbc33f0080f1000bc0c00c0c0cf0c403e
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 21293765397
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1078ca04002d61582c2ad20000a0400000032812ad20019850002999382c000000006000004e0f1800001583c600002ce1582c
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55c2b0abf00010ac1e5c05580cc9a70156c9c2afc0558000483000a0001638002ce0f58e000b583d6380003270797
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551154283266) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0ace1533270ac1938560f9c1e03300030000), (unpackWindows 4 3 5 0x15655a40028000), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551154283266) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 23853765397
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f0c0fcf03ffc3f830fe3c3f8f0330c0f800f1fc00bf00c000c0f00cfc0c400fe
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 813813437
noncomputable def c2267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00cfc0f3f0fcfc0f0f0000c3f03003cc3f0f0
noncomputable def c2267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3cfccf00f3c0fcf0333cfffc0f03cfc0f0f33c
noncomputable def c2267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2267tll c2267tlr
noncomputable def c2267trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0cf34f3cdfcf34f0cdfc0c400f1033c7f0cd
noncomputable def c2267trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccf0333cfcc303e3ff37ffcdfc0083f3e
noncomputable def c2267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2267trl c2267trr
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2267t⟩
theorem c2267tll_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tll.values = true := by
  decide +kernel
theorem c2267tlr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tlr.values = true := by
  decide +kernel
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2267tll c2267tlr (by decide +kernel) c2267tll_closed c2267tlr_closed
theorem c2267trl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trl.values = true := by
  decide +kernel
theorem c2267trr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trr.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2267trl c2267trr (by decide +kernel) c2267trl_closed c2267trr_closed
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 813829437
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c7c0d3337c3c00c3c3030f3c31
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 813893437
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc0230f8cfdf0c40f1f3f4ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
