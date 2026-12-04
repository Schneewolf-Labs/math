import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def c1021M : Machine 4 := unpackMachine4 16124949437
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c4c3d33f3cfc00c3c30f0f0ffc
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f303fc3ff0ff8ffefff4c3e03fbffe
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 16124949457
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf0f4cfdf3f40f100c0cfc3ff0c3d
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3fe30f80fe33f8ffe
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 16124949477
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30f8cfdf3f4ffd03c4c3d00c0cfc3ff3c3d
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 16316949217
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f4ffdfff7c3d00c00f130f4cfd
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f333f83fe3ff80ff
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 18109765277
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0f133c7cf1c03303100c303000300f1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f30fbc3ef00fc3f
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 18109765557
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4cf1f3c703100c003cc0f00f1
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3ff0fbc0330fc0ff
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 18110621217
noncomputable def c1027tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59c68c8e8016638c6340059b2318d0016718c634005980718d0000000006010538000180be66000e340059d1918d0
noncomputable def c1027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ee3a332840004634615ba0a000e875f7400746150000000ca04000468c2810000cd68a040003234615
noncomputable def c1027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2161442292353) c1027tll c1027tlr
noncomputable def c1027trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba0a0000e08007c68cd5d03ee38d1994002b231a4d7df201c6934002d191a4d000a38c6934002c631a4d
noncomputable def c1027trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e0002ebc0fb80004030000002de5c002c6349b27df201d26c80028e349b2000ac8d26c8002d19a9ea
noncomputable def c1027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1027trl c1027trr
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85568829) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x519a8c68c8d071a00748c62c8c4718d19100e31a300018000), (unpackWindows 7 3 5 0xfbe40fb800f7dd174140028000), c1027t⟩
theorem c1027tll_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tll.values = true := by
  decide +kernel
theorem c1027tlr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tlr.values = true := by
  decide +kernel
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2161442292353) c1027tll c1027tlr (by decide +kernel) c1027tll_closed c1027tlr_closed
theorem c1027trl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trl.values = true := by
  decide +kernel
theorem c1027trr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trr.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1027trl c1027trr (by decide +kernel) c1027trl_closed c1027trr_closed
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85568829) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 18110629217
noncomputable def c1028tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c43cf00cfc03ff00ccc3f330000c0f030fc0c030f0
noncomputable def c1028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f340ccd3f33403cd0c33730cdf0034030df0c34f0cd
noncomputable def c1028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1028tll c1028tlr
noncomputable def c1028trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccf8033ef0cf8333e00cc80f323c0c80c323f0c8303e
noncomputable def c1028trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccffcccfc00ff033fc303f3c30c0cc33f30c333f
noncomputable def c1028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1028trl c1028trr
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 5 3 2 0xfcc3f00), c1028t⟩
theorem c1028tll_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tll.values = true := by
  decide +kernel
theorem c1028tlr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlr.values = true := by
  decide +kernel
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1028tll c1028tlr (by decide +kernel) c1028tll_closed c1028tlr_closed
theorem c1028trl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trl.values = true := by
  decide +kernel
theorem c1028trr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trr.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1028trl c1028trr (by decide +kernel) c1028trl_closed c1028trr_closed
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 18110637217
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf334c3203c70f100c3c30c0c700d
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf3ffcfc0ff30fc33ff00ccc3f30f33f
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 18110701217
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8ffdfff43fd33f7cfdcff4ff10fc73f103c4030f0c3031c3c7ff1
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffc0330fcffe33fbcfefff80ff
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 18110717217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcfd30c8c3e03c70f100c3c30c0c4cfd
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 18111365397
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fcf030c0f303fc0cc3ec3c4c32c0c403003330cc03c7c03
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 18111365557
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c3ecfc4ff1ffc40f1c3c70fc00c00fcc0c43f1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3ff3fbc03f0fccff
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 18173829217
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f803ec0fb302c008302c308ccd03c40cd3cc003030c3c30fcc3ccd
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff3cfcc3ff0fff3f330ff03030ff3eccf8f3ef00fcc3
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 18173909217
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f103f4cfd0cc0f3000c0c30f0c3f30
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fb33e3cf80fecf0b03ecc0b0c20f08c3e
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1035tll c1035tlr
noncomputable def c1035trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fcc30f0cfc3f00ff03cff8ffefff8cc3
noncomputable def c1035trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c1035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1035trl c1035trr
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035trl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035trl.values = true := by
  decide +kernel
theorem c1035trr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035trr.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1035trl c1035trr (by decide +kernel) c1035trl_closed c1035trr_closed
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 18174629217
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc8f3cdf00c800f1000c33030fc3c3c0cd
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc3f3f003fcf3c30fcfbc0fe3c00c303f
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0x3c3f00), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 18174701217
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3effc40fdc3f43f1cfc40f100c0c30c3c4ff1
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3ff3fbc03f0fccff
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 18174717217
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec3f703230fb0f100c0c3003c40fd
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcfc3f00c3c3cf0ffc3
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 18175429217
noncomputable def c1039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff340f10fc43cdf3c0ff000c00f033c3ff0
noncomputable def c1039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c3e0cfb33ecfc803e0ccb332c3cb03e
noncomputable def c1039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1039tll c1039tlr
noncomputable def c1039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3330fcc33ffbc03c3f8cfecffbf03
noncomputable def c1039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c1039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c1039trl c1039trr
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tll_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tll.values = true := by
  decide +kernel
theorem c1039tlr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tlr.values = true := by
  decide +kernel
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1039tll c1039tlr (by decide +kernel) c1039tll_closed c1039tlr_closed
theorem c1039trl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039trl.values = true := by
  decide +kernel
theorem c1039trr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039trr.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c1039trl c1039trr (by decide +kernel) c1039trl_closed c1039trr_closed
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 18175509217
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fb0323ff7ffd0fc80f10fc7cf000c0cf00fc03fd
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3c330ffffe0ff8ffef00fc3f
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 18366085257
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc00ff0c0f8f0030c30c00f1cc008030c000c0300c300c4c03e
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 18367685257
noncomputable def c1042tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc3c30cf0cf3c30f00c000c0300ccc0300f0c
noncomputable def c1042tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ec0fc4c3f1cc0cb00f1300c7c031003c403f1
noncomputable def c1042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c1042tll c1042tlr
noncomputable def c1042trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f0cf0f33c33cf0cf003f03f830fecc3fbf003
noncomputable def c1042trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fff03ff30fff30ff003ff00ff0c3fc03ff
noncomputable def c1042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c1042trl c1042trr
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1042t⟩
theorem c1042tll_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tll.values = true := by
  decide +kernel
theorem c1042tlr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tlr.values = true := by
  decide +kernel
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c1042tll c1042tlr (by decide +kernel) c1042tll_closed c1042tlr_closed
theorem c1042trl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trl.values = true := by
  decide +kernel
theorem c1042trr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trr.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c1042trl c1042trr (by decide +kernel) c1042trl_closed c1042trr_closed
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 18365445277
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c4cf1f3c7c0c00c303030300f1
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3ff0f8003f00fc3f
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 18366085277
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308c02cc08f023c300f100c03303033002
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30cc3f3cfff0330f8f3ef00c0c3
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 18366245277
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff000cc03f00c002c008c0c00c000c03c4c3e
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 18367685277
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb332c3c8cf23c300f100c03303033032
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcf3ffc0fcc33cf83fef00c3c3
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 18367845277
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc80f2c3c8f0c03c4c0c00c03300c33032
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fcfc3ff0cc3f330fcc33cfbc03fc0c3c3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 18364805337
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0f100c000c3030c3e
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 18364813357
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc00d00c0c0c03c4c3e
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 18364837357
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000fc0330fc00d00c0c0c03c4c3e
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 18364853357
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc00d00c0c0c03c4c3e
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 18364877357
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000fc0330fc00d00c0c0c03c4c3e
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 18364893357
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ef00cc3f03c403d00c0c3030300fd
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 18364941357
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc03d00c0c0c03c4c3e
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 18364957357
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f030fc03fc0fcc330f80f100f4c0c00c03303c30f3e
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 18364805377
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f030fc03fc0fcc330f80f100f8c0c00c03303c30f3e
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 18364805397
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc03f00c03f03c4c3e00c000c3030003
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 18364869437
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f34c3c3cf00f1fcc3cf000c3c300cc3ff0
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcf3ffc0c0c30cf8f3ef00fcc3
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 18364949437
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff4c3c3cf00f1fcc3cf000c3c300cc3ff0
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcf3ffc0fcc33cf83fef00c3c3
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 18366085457
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc0330fc0ff30f80f1f00bc3c00c0c3cf0c7c3e
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 18367685457
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0c8c3e33fbc3100c0c3cf0f00f1
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 18366085477
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330ffc0200c0c3c03c4c3e
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 18367685477
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3e33f80f100c0c3cf0f3c32
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 18364805537
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33f8ffef00c0ff
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 18364805577
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc3c3fc0fcc3ff0c0fe30f8f3e3cf00300cc0c3c03c7c03
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 18364805597
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f03c403030f0c3e
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 18430621217
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd0034c0d0c37ff000c7f3000c3c30f3c00f1
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03ffcc3ff0cc3f3cfbc0330c8f3230fbf03
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 18430637217
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf323f34c323c34c0d0c34ccd03c7ff000c7f3000c3c30f3c000d
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0cfcf3f00fcfc3ff0cc3f330cf03fc0cc033cf8003f00fcc3
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 18428893377
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ef00cc3f03c4c3d00c3c30f030cfd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 18428893577
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f4c3e03c4c3d00c3c30f0f3c3d
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 18428957217
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f30f403003c4c3e
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 18492805217
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fc0ff30f803003c7c03
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 18684853257
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ff30f8ccdf337c3303c4f0cfc3030c00c3c30cc330f1
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 18684853357
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103034330cfcfc3fff00fc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc00ff3ccccff330c0fc3c3e3c0ccffcd3f334f3cd0c0f8fc33
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 18684853377
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd0fc3000f10f033fff00c030330cff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc00ff003ccf3333fccc303f3c0cc0c3e0f0f8003e3cf34ffcd0c0f8fc33
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 18684853457
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c4f3c00c3c300cf3f3c
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30fbc3ef0cfc3f
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 18684853577
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0cff03ffc003c430fc000c3f0300ccf03cfc
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0ff30c0fcf033033f803fe03ff803f3
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 18685181217
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1ad3d2ca2002ab24000635a281946400014340fb8003c25914c0000a06359000028100000000601f748000180314c0000a040000003281
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e0002edc0028f1a96a03ee000120c000000d797000a0001a3a51a800092a016401e23a4a628000302ac8a0000c08b288003962
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013760861) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e3401e00018000), (unpackWindows 12 3 5 0x3ef28d635900b22ca2003e45318a6ac8a53140028000), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013760861) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 18685501217
noncomputable def c1079tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac1601e34b4000635a28182d6000f0740db8003c1d2c26000df82b0980037e0000000006016b380001806dce00006000000003281
noncomputable def c1079tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5ae35aac1ad6a37e2b0405ae35aac12d6b8d6ab0405a8df8ac1ad603c6b4b40000f1ad35000a37e2b04b5a8df8ac1
noncomputable def c1079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779552402733) c1079tll c1079tlr
noncomputable def c1079trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5a8f1a86a2d6a01be18ab5a806f862000a3c6a1a8002800048e2d6001bf136b58006fc4d001a01e357405a806f862
noncomputable def c1079trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5800789eb2d60000d6feb5800035bf016001e27ac000000969782d60000e0c0db8000383ac16000163c0068000ba7
noncomputable def c1079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979246745706) c1079trl c1079trr
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23622777933) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf1a00f001bc0018000), (unpackWindows 12 3 5 0x36f5ad4b5a80b5ad605ac0058000dac1705ac0028000), c1079t⟩
theorem c1079tll_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tll.values = true := by
  decide +kernel
theorem c1079tlr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tlr.values = true := by
  decide +kernel
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779552402733) c1079tll c1079tlr (by decide +kernel) c1079tll_closed c1079tlr_closed
theorem c1079trl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079trl.values = true := by
  decide +kernel
theorem c1079trr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079trr.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979246745706) c1079trl c1079trr (by decide +kernel) c1079trl_closed c1079trr_closed
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23622777933) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 18686301217
noncomputable def c1080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3430cd00c34330d03c340c31003c7fff0fcfc0fff0000c40c0d
noncomputable def c1080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1080tll c1080tlr
noncomputable def c1080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f83c3e0f00833020fc083fcd3ff3433cd0f334fccd3cf343002
noncomputable def c1080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc00ff000fc303f030fcf3330fcccfc333c0cc3c330ccccff33
noncomputable def c1080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1080trl c1080trr
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1080t⟩
theorem c1080tll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tll.values = true := by
  decide +kernel
theorem c1080tlr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlr.values = true := by
  decide +kernel
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1080tll c1080tlr (by decide +kernel) c1080tll_closed c1080tlr_closed
theorem c1080trl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trl.values = true := by
  decide +kernel
theorem c1080trr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trr.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1080trl c1080trr (by decide +kernel) c1080trl_closed c1080trr_closed
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 18686621217
noncomputable def c1081tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d0cc340c31003c40c0d3ffc3fff0ff3c0f3f0fcfc00031
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c8f3cd0ff34ffcd0f334fccd0fc3430cd3c33433cd
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcff330c0fc3c3f3c0ccfc330fcc8303e0f0f8f333
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1081t⟩
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  decide +kernel
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 18686781217
noncomputable def c1082tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59d67150472000f4940003ace2810001ae70a06b3a800050da94e0000a06b3a8000281000000006023948000180394e0000a040000003281
noncomputable def c1082tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaeb3ad54002aaceb552d66ab3ad56759aaceb55aceb6759d34b59800ab55016a0559d36b3a815674d016b6759d36759800ab55
noncomputable def c1082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16109125) c1082tll c1082tlr
noncomputable def c1082trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27528000382000a0001a38008807ae65016a01ea7c4a728000382aceaab3a76405abace9d99d66eb3ad56b3a800a9d9016aab3a766b3abace9d9
noncomputable def c1082trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2200032dc0028f5caf20472000120c000000d8972d67675aaea759d9d6aba2d66055aaea7598156aba000b675aae8b598003aea
noncomputable def c1082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704084568746) c1082trl c1082trr
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780000881493) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xf5c00f567580ab3ace559c00280018000), (unpackWindows 12 3 5 0x47359d405aceb32d660046a539ca79d4a53940028000), c1082t⟩
theorem c1082tll_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tll.values = true := by
  decide +kernel
theorem c1082tlr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tlr.values = true := by
  decide +kernel
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16109125) c1082tll c1082tlr (by decide +kernel) c1082tll_closed c1082tlr_closed
theorem c1082trl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082trl.values = true := by
  decide +kernel
theorem c1082trr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082trr.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704084568746) c1082trl c1082trr (by decide +kernel) c1082trl_closed c1082trr_closed
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780000881493) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 18686941217
noncomputable def c1083tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15f08420f4af7c21083d00003b630d40da8003b1d7cea000ec74002c21083d00010841454000420a28100016c60a06753800018000000000601b5380001800000000ca040006210515
noncomputable def c1083tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7bde3b631340068076c557bdf6c620f4057db1883d2bdf6c620f4af78ed8c4d2bdf8c420f4002e31083d015f8c420f4af7e21083d000b88420f4057e21083d7bdf88420f5ef7e31083d
noncomputable def c1083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128091351101) c1083tll c1083tlr
noncomputable def c1083trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7bdf8c41f08af7db187c2015f8c41f08af7e2107c27bdf8841f08af7e3107c27bdf0841f08057c2107c22bdf0841f08002c2107aa000a0001239ef7800048e000b8841ea8057e2107c2
noncomputable def c1083trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf780099bf7bde00266fc0068000aa77cea0000e0c00000096977be60002a9c0028ed87e27bde3b61f8805780767e22bde000df69ef780037da7bde01d9f880da8000383
noncomputable def c1083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128117598146) c1083trl c1083trr
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128559434837) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb6303b6003b6310c42108400018000), (unpackWindows 9 3 5 0x3e75036af7cdef795ef015e00340028000), c1083t⟩
theorem c1083tll_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tll.values = true := by
  decide +kernel
theorem c1083tlr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tlr.values = true := by
  decide +kernel
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128091351101) c1083tll c1083tlr (by decide +kernel) c1083tll_closed c1083tlr_closed
theorem c1083trl_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083trl.values = true := by
  decide +kernel
theorem c1083trr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083trr.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128117598146) c1083trl c1083trr (by decide +kernel) c1083trl_closed c1083trr_closed
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128559434837) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 18687101217
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc343f0d003c7fff0000c40c0dff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc00ff3fcccfc333cccc303f0f0f83c320c0f8ffcd3f334f3cd0c0c8f033
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 18687901217
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc343f0d003c7fff0000c40c0dff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc00ff3fcccfc333cccc303f0f0f83c320c0f8ffcd3f334f3cd0c0c8f033
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 18684869237
noncomputable def c1086tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03300c3033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c1086tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc4cf103c70f1f3c73ccf3303cc033330c3c33f0cc333fcc
noncomputable def c1086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1086tll c1086tlr
noncomputable def c1086trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfffef0cfcfefcf8cfe3ffb33ef0f833eff34ccdf334fcd30f8f3e
noncomputable def c1086trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0ffff3ff0fcf3fffcf0f333cfcf330fc0ff
noncomputable def c1086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1086trl c1086trr
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tll_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tll.values = true := by
  decide +kernel
theorem c1086tlr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tlr.values = true := by
  decide +kernel
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1086tll c1086tlr (by decide +kernel) c1086tll_closed c1086tlr_closed
theorem c1086trl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086trl.values = true := by
  decide +kernel
theorem c1086trr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086trr.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1086trl c1086trr (by decide +kernel) c1086trl_closed c1086trr_closed
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 18684869337
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337fccfc33ccc03c7c0c0030c0cf3c0030f0c3f30ffc0f0c
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcf3f30ffc3ffcffcf3fccc0f3fcf8c3e0cf8f3ef0cfff3
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 18684869357
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff0c0fcf0333c3cc333f0c0f8f00d3c337f00c000c3f030003c4333e
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 18684869377
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fcdff34ccdf333fcc03c7ccd
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1089tll c1089tlr
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcf3f30ffc3ffcffcf3fccc0f3fcfbc3e0cf8f3ef0cfff3
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 18684869397
noncomputable def c1090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c1090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8fcdff34ccdf333fcc03c7ccd
noncomputable def c1090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1090tll c1090tlr
noncomputable def c1090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3303cfc333cfbf3e30ccf33
noncomputable def c1090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcf3f00fcc3ff0fff3f
noncomputable def c1090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1090trl c1090trr
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1090t⟩
theorem c1090tll_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tll.values = true := by
  decide +kernel
theorem c1090tlr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tlr.values = true := by
  decide +kernel
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1090tll c1090tlr (by decide +kernel) c1090tll_closed c1090tlr_closed
theorem c1090trl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trl.values = true := by
  decide +kernel
theorem c1090trr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trr.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1090trl c1090trr (by decide +kernel) c1090trl_closed c1090trr_closed
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 18684869437
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340f1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff3cfcc3ff0fff3ff3cff3303cff3e0cf8f3ef0cfff3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 18684869497
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340f1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3fff3ff0fcf3f03ffff303cfcf3f0cc33e3cfbf3efcccc3f
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 18684869537
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f13337ccd3ff3ffc33f3cfc0ff00f1
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc33fccc0f3fcf8cfe30f833e3cf8ffe
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 18684869557
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc303f3c0ccf0f30ccfcf0cd0c0fbf03c000c3f030003c4333e
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 18684869577
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3ef334fcdfff00f13337fcd
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff3303cfcf33ffbffe33fbcfe0ffbc33
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 18684869597
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8fcdff34ccdf3f3ffc03c7ccd
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1096tll c1096tlr
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff3cfff3f33fcc3ff3cfff3fcccf3efcfbc3303cfc3f
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 18686181217
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0fbc33f0ffc0233f7cfd03c4030f0c3c31f0f4c3e
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 18687781217
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbcfdf0c8c3e03c7c3d00c3c30f0c4cfd
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 18684933257
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd03f40f10fc70fd3f33ff00f303f000c3c303fc3fcc
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcffef0ccc3e3ff7ffd33fbc3f
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 18684933377
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f4fcfd0ff303f0c0cf3000f10c033f3f0fffc3fc30000c3f030ffcc03c0c
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f003fc0cf33fccc00f30c0fc0f3e3c0cc0c3e000f8303e0f0f8fc33
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 18684933457
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff3f4c3ef0cfffc03c43fc00c3c303ff0cfd
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 18684933477
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f4c3e3ff3ffc00c3c300ff00f1
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 18684933577
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc00ff03ff8f03303fcc00f13c3f433fc000c3f0300fff0303e
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 18684941217
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ffbc3330fccff
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 18684949217
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc33fe3cffbf3fe3c3f7f0fd000c3f030003c4303e
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 18684957217
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cfcfd30f80f100c3c3033f4c3f
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 18749765337
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03ffc0230fbc33f033c3100c000c30300f1
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 18749765377
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03efc008303e3c0fbf031000c0f00cfc03000f1
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fc30ff3c3fff03ffc0cc303f3c0fc00ff
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 18749765537
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7ffc0ff0ffcf0c40fc33f0c3c00c03f0f0f3cfc
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcffe30f8cfef0cc0ff
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 18749765577
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe3c0cc303e0c3f8f0fefc0c400f1000c0f03cfc0f3f002
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0ff00ffc33ff003fc30ff0c0fcf03ffc0fcf0ff
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 18749765597
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03fc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 18750085217
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fcc3ef0f80f100c3c31f00bc33
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 18750621217
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x188d1856e928003a1d7dd201d1854000468c28100018d68a0400046346157dd20000a04059b3118d0016746623a0059c6318d0000000006012538000180016788c63400000003281
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb797001e0002ebc002b31a9ea000b18d26c8002e2349b203ee000120c007d198d5dba4a0000e08002e231a4d0000cc6b4f4002c631a4d000acc46934002800058e
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67526773797) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xcc6a8cc62348c6801d1988e2318c623a300018000), (unpackWindows 6 3 5 0xfb800f7dd374940028000), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67526773797) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 18750629217
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cff33e3c0cc333e3c0fbf03e3ccfbf0323c337f0cd003c40030fc0c3f031fc034303e
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcff0f3fcfcfffc3fc30ff3c3fc0cfffccfc333f3ccfcf03ffc3cc303ffc0fc00ff
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 18750637217
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccdf0c80f100c3c30f0c7c0d
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3ffcffc3f33cfcf330fc33f
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 18750701217
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0cbcfd0ff4ffd03c43f100c3c30f0c4cfd
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33f8ffef0cc0ff
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 18750709217
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff8ffdf0c8c3e03c4cfd00c3c30f0c7cfd
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 18750717217
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdf0c80f100c3c30f0c4cfd
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 18751365337
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001ad0ca0400abe58d5c00012c6b55000a9e58d5cadd20000a06b789e4f934ade2f93e4d2b74800791400000000600000635a180056e03cb09015bc9f2c44
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b8d6aebc15bcb1a8eb0000002ea5c0006b4ba97002a0002ebef1680f27e2bc5b27c9f88002800058eade2f961ba6e928000382000b8d6963815b8000483
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987315791593) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x31ad4b1a7cb079624f900f27c9e793c0038000), (unpackWindows 5 3 5 0x2b7002b5bc6b748000), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987315791593) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 18751365537
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0cbffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33f8ffef0cc0ff
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 18751365577
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff0330cff8f3fefcff800f1fc0cbf0fc000c0f0fcfc0c4303e
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 18751365597
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc33f0c8c3ef0c403033f3cfc03c4c3f
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 18751685217
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3333fbcfef0c8030f0c40f130f8c3f
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 18813765337
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ef0ccc3ff0300f100c000c3033c02
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 18813765377
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3303cfc3f30fbc0200fbc0c00c0c0c03c7c3e
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 18813765537
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcffe30f8cfef0cc0ff
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 18813765577
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe30f80fe33f80f100c0c3cf0f3c02
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 18814621217
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f748003a1d03ee01d3094000463461500011a30a04000635a281000188d1854059d3118d001663a623a0059c6318d000000000602e938000180016788c63400000003281
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2de5c0078000baf000b88d26c8002d31a9ea03ee000120df748000382000a0001638002d311a4d000b18c6934002e231a4d001e3a63574002c6349b2
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87141693) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x298d0e98c46918d003a5311c46318c40018000), (unpackWindows 5 3 5 0x1f7001efba40028000), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87141693) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part182
