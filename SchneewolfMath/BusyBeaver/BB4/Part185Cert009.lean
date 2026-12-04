import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c1147M : Machine 4 := unpackMachine4 15363479437
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f70fcf0c40f1c0f0c3c00c0c30f0c00fc
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccef338c3fcf08fc233f7cfd0f0bfc2
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 15369879437
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c40fc00c3c3030f30fc
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc038ccef338fc200083c2cf0bfc2
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 15373079437
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3103c70f103f30fc00c3c3030f0c31
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcce00ff03f033b0cecf08fc2ff08cce
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 15385879437
noncomputable def c1150tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd14ef7ccc8002dbe4b2e0d1480bccc834525df3320003000389400000000600d14800018001a2000123000b1792cb8
noncomputable def c1150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d58005df101a25e65a94068ef996a50001c966b64000000328101a25e49390068ef924e48b560000a0406880036a5
noncomputable def c1150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 925210836) c1150tll c1150tlr
noncomputable def c1150trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd16ef7be2e345a00178b8d1680bbe2e345a5def8b80004b353028b565def7c62d5ef7bdf100000194c08000724eb1a
noncomputable def c1150trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x345bbdf179cd1680bc5e7345a5df179c0036f9274601a25df24d8068ef7c936000c5e49d18d16800058f
noncomputable def c1150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28052277558) c1150trl c1150trr
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2393773948401) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdef85df005e6f7b2ef602ef92cef922f2400140018000), (unpackWindows 4 3 5 0x1a268b40030000), c1150t⟩
theorem c1150tll_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tll.values = true := by
  decide +kernel
theorem c1150tlr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tlr.values = true := by
  decide +kernel
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 925210836) c1150tll c1150tlr (by decide +kernel) c1150tll_closed c1150tlr_closed
theorem c1150trl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150trl.values = true := by
  decide +kernel
theorem c1150trr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150trr.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28052277558) c1150trl c1150trr (by decide +kernel) c1150trl_closed c1150trr_closed
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2393773948401) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 15395479437
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0fc3c233f7cfd33f80fcf0c4c3c00c3c30f0f00f1
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 15401879437
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f133c7cf130f00fc00c3030f0c3c31
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 15405079437
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff3f43c233fbc3103c4c3c00c3c3003f0cfd
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 15411479437
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3fbcfdf0c40f133f43c2
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 15417879437
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3fe3ffbffe0f08cfe03c4cfdf3f7cfe
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 15421079437
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f83c233fbc3f33f7c3103c4c3c00c3c3003f3cfd
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 16646679437
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4cf1f3c40fcc3f3c3000c303030f00f1
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3fcf38fceff38fc2ff083c2f3f7c02cf083ce
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 16669079437
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c2cc3f7f002fc3c400f13c3c430fd303f3303c003f0f030000c3c0300c0f3c0fc
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3fcfcfcff3ff3cfc0f3f33cfc3f3ffcf3b33ce3cf3bf3c2ccf08f3c20cf38f03f
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 16678679437
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcffefff83c2f3f7c020ffbcf103c4cf130f0030c0c3c3003f0cfd
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 16701079437
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd003c4f0f1fc3c4303c000c3c0303c0c000fc
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffff3fe00f0833fe3cff8f03f
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 18112279437
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fffc2f00f3c2c0083c23f08cfd03c70f103f0030f0c0c3cc3f3cfd
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 24704279437
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ff0f0fffd0f0bcfd03c4cfd3ff7c3f
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 24768279437
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fffd03083c2f3f43fd03c40fd33f4ffd
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 24832279437
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f00f000c3c300fc00fc
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3c20f0fcfd0fc4cfd0c0bc3f
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 25088279437
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ff3f4ffd0f08cff
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 25344279437
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0f083f30fc4cfdf3f7c3f
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 25408279437
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f7cfd0f08cff
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 25472279437
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f7cfd0f08cff
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 295437
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43c203c4ffcfff0cfdf3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 303437
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ffdfff7cfd03c43f133f43fd
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 221111437
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030c3f403c200f3800fc000c0f0300c0f000f1
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 413111437
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0fff00c0f03c3c3f0c0ff30000c0f030030c0f3f0
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300f0803ce03f383cfd033f000f10c3f43ffd
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 477111437
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f03f3c0c0f0fff0000f00c3c3fcc0fc300fcc0f030000c030300f0c0f3f0
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce03c0c03c20fff400c200f3830fd033f400f1033f00c31003f43cfd
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 541111437
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc0c0f03f3c003f0f3f0000c0f03003cc0fff0
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c03ce03f380c02033c430fd0fff403c2
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 605111437
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0303c0f0f03f3c3fcc0f3f0000c0f0303f0c0fff0
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c0fce0000c0c030fff403c2003c430fd0f3f403ce
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 797111437
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f380f330c3f403c200f3800f10cfc4303c000c0f030003f03ff1
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 861111437
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd00f0bc0fc003c430fdcc0f000fc000c0f0300c0f0c0fc
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc3f33cfcccff3330f3bc3ce3cf0bf3c200f380f33
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 1117111437
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc03ce03f383ffd033c430fd00f080cfc0fcf000fc3ffc000303c0c0f3f00c0f000f1
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1245111437
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10fcf000fc033f0fff0000c0f0303cfc0303c
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc0cf300fcc0fce0fff403c200f380f33
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 253111437
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30c3f403c200ff800fc000c0f0300c0f000f1
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 445111437
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0303c0fcf0f3f0000c0f03003cc0fff0
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03fe03ff83ffd003c40cf10c3f403c2
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 637111437
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033f0303c0f0f03f3c3fcc0f3f0000c0f0303f0c0fff0
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f0300f0803fe0c3f43cfd0fff40ffe
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 829111437
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff80ff30fff403c200ff800f10c3f4303c000c0f030003f033fd
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 1277111437
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30c3f403c200ff800fc000c0f0300c0f000f1
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 1280319437
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfd0f080fc00c3c3030f00f1
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 2944319437
noncomputable def c1186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c1186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3f3cf0f033c3cf00fc
noncomputable def c1186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1186tll c1186tlr
noncomputable def c1186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fdfff00f103f4cfd
noncomputable def c1186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cfc3fff43c20f0ffc3
noncomputable def c1186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1186trl c1186trr
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186tll_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tll.values = true := by
  decide +kernel
theorem c1186tlr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tlr.values = true := by
  decide +kernel
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1186tll c1186tlr (by decide +kernel) c1186tll_closed c1186tlr_closed
theorem c1186trl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trl.values = true := by
  decide +kernel
theorem c1186trr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trr.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1186trl c1186trr (by decide +kernel) c1186trl_closed c1186trr_closed
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 3008319437
noncomputable def c1187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3c3fc3ff000f3f3033c3c3000c0c303cc3cf0
noncomputable def c1187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dfff033103c7cfc0ff00fc3cf3f3c33f0ffc
noncomputable def c1187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1187tll c1187tlr
noncomputable def c1187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff40c20ff73fd3ff70fd33f7f3dccf4f3d03f7cfd
noncomputable def c1187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cfc3ff0fcc3030ccc30f0c0cf
noncomputable def c1187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1187trl c1187trr
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187tll_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tll.values = true := by
  decide +kernel
theorem c1187tlr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tlr.values = true := by
  decide +kernel
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1187tll c1187tlr (by decide +kernel) c1187tll_closed c1187tlr_closed
theorem c1187trl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187trl.values = true := by
  decide +kernel
theorem c1187trr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187trr.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1187trl c1187trr (by decide +kernel) c1187trl_closed c1187trr_closed
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 3584319437
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3fcfff30f3f3fd0f0bcfdc3f4cfd0ff43f3
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 3648319437
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f103f7ffc0ff0ffc03c40fc33f0c3c00c3c30f0f3cfc
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fff30fccff30f3cffdfff43fd33f7cfdcff43c2
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 3849919437
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f3c0020f0800e03f00f100c3c3030f0cfd
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 3853119437
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3c0020f080ce03f00f100c3c3030f0cfd
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 3859519437
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf000fc3ffc0303c0ccf0f0f03f3c00330000c0f03003cc0f3f0
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0333803ce03f383ffd00f0830fd003c40cf10cff400ce
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 3865919437
noncomputable def c1193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3c0fc33f0ffc00f0c3c033000c3c30fcc3cf0
noncomputable def c1193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7ffc03c43f1f3f03fcfcf00fc33f0ffc
noncomputable def c1193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1193tll c1193tlr
noncomputable def c1193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bf020f0800e0008302f3f4ffdfff4f02
noncomputable def c1193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cfceff383cfc3383ce3c3bf0e033b3ce
noncomputable def c1193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1193trl c1193trr
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1193t⟩
theorem c1193tll_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tll.values = true := by
  decide +kernel
theorem c1193tlr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tlr.values = true := by
  decide +kernel
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1193tll c1193tlr (by decide +kernel) c1193tll_closed c1193tlr_closed
theorem c1193trl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193trl.values = true := by
  decide +kernel
theorem c1193trr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193trr.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1193trl c1193trr (by decide +kernel) c1193trl_closed c1193trr_closed
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 3875519437
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f43c203f80fc00c3c3030f00f1
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 3878719437
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03e33f43c203f8c3103c4c3c00c3c3003f0c3d
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 3881919437
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2f0083c233f4cf1f3c7cfd03c40fcc3f3c3000c303030f30f1
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcffffb3fe3ff83cff3fb0fe33fbc3eff08c3e03f83fe
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 3885119437
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3cc0f0f3cfc20f0b3c203f8cfd03c70f103f0030f0c0c3cc3f3002
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 3891519437
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d531bc6ec0cf48003ac4000d1bc6ec0cf48071bb04d5201c6ec0cf4c6f1bb0000c000de51e9a800048caa6a0001231354800018000000000600cf48000180019e00012300030071bb0
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a9ac6f14dc0000000ca04067c6f14dc7a6a01c5372a9a80714dc7a6b1bc53700030e377cc000d78ddf30cf4de37ac433d238deb113548e37ac44d5378deb1006780714dc
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869060) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x46f33020198000e2baa9ade375a5019f78dd695e9ade375a500000194c080678e375a57a6a38dd695e9a80035a5000178de66406780035a5aa6a000d696a9a8e375a5
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf4c6eb6574d531bad95ccf4806b657000c01ad8fc00346eb63f4d5201ad95c0665e378ae7a5978de2b9e960e378aeaa58000e2b80660e378aeaa5838de2baa965e378ae
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2101849634990) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14907801) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b8e378de201c40018000), (unpackWindows 7 3 5 0x154d5e9a80cf4d5267a40030000), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869060) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2101849634990) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14907801) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 3894719437
noncomputable def c1199tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xd100e7bcb405a3900e7bcb48e6390000048cce6390000048c0000600003894cc72900000180000d10000048c000000000018001a2900000180b47290000018005a390000048c
noncomputable def c1199tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x347311cf6dccc3473100003ccc8e73100003ccc002d11cf6dccc8e639db67bcb4ce639db67bcb4ce63900e7bcb4000d1db67bcb405a39db67bcb4002d100003ccc
noncomputable def c1199tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504932316396724) c1199tlll c1199tllr
noncomputable def c1199tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x169edb38ec01a399edb38ec01a39000738ecb4739000738eccc739000738ec000061cf6d8d4000066cf6d8d4002d16cf6dccc347316cf6dccc8e7316cf6dccc00016000738ec
noncomputable def c1199tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8e73100073db90000600073db9002d100073db93473100073db905a39000035a58e639000035a5cc7399edb38ec0000000003281000d1000035a5ce639000035a5
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3174537547692268) c1199tlrl c1199tlrr
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2505997939039436) c1199tll c1199tlr
noncomputable def c1199trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xd16cf6d5e505a396cf6d5e505a391cf6d5e58e6391cf6d5e5ce6391cf6d5e5000001cf6dad9000006cf6dad9002d19edb3db9347319edb3db98e7319edb3db9000d11cf6d5e5
noncomputable def c1199trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xce1cf6d9ae05a2e000039ae8e62e000039aece62e000039ae0000000e7bb1a00000db67bb1ace6396cf6d5e50000000065302000009edb5302000ce000039ae
noncomputable def c1199trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504934129325541) c1199trll c1199trlr
noncomputable def c1199trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcc73900e7b6c600016db67b6c60001600e7b6c601a3900e7b6c6b473900e7b6c605a2e6cf6d9ae8e62e6cf6d9ae8e62e1cf6d9aece62e1cf6d9ae000ce6cf6d9aece62e6cf6d9ae
noncomputable def c1199trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8e7319edab7678e7310006b767002d19edab767347319edab767000069edab747002d10006b767b4739db67b6c6cc739db67b6c6000060006b747347310006b767
noncomputable def c1199trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28835796465350) c1199trrl c1199trrr
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 99154100935086) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28434972089) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xdb67b00e7b9edb3000736cf6d1cf6d0000300000), (unpackWindows 13 4 5 0xcc739b4739ce6398e63905a3901a39000168e73134731002d1000d10000600000), c1199t⟩
theorem c1199tlll_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tlll.values = true := by
  decide +kernel
theorem c1199tllr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tllr.values = true := by
  decide +kernel
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504932316396724) c1199tlll c1199tllr (by decide +kernel) c1199tlll_closed c1199tllr_closed
theorem c1199tlrl_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tlrl.values = true := by
  decide +kernel
theorem c1199tlrr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tlrr.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3174537547692268) c1199tlrl c1199tlrr (by decide +kernel) c1199tlrl_closed c1199tlrr_closed
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2505997939039436) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trll_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199trll.values = true := by
  decide +kernel
theorem c1199trlr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199trlr.values = true := by
  decide +kernel
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504934129325541) c1199trll c1199trlr (by decide +kernel) c1199trll_closed c1199trlr_closed
theorem c1199trrl_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199trrl.values = true := by
  decide +kernel
theorem c1199trrr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199trrr.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28835796465350) c1199trrl c1199trrr (by decide +kernel) c1199trrl_closed c1199trrr_closed
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 99154100935086) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28434972089) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 3897919437
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f43c203f80fc00c3c3030f00f1
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 5184319437
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c2000c00f03f00f100c3c3030f0cfd
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 5312319437
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0f08003003c0f133f4c3c00c3c3003f0002
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 5504319437
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c2000c00f03f00f100c3c3030f0cfd
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 5568319437
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc400f103cf000fc000c43ff0000f0f030000c030300cfc0303c
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf00f3c03c303f0c000f0330803c20c3f40ffd003080003
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 5632319437
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0f08003003c0f133f4c3c00c3c3003f0002
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 6144319437
noncomputable def c1206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f0f03c003f300fc003c300f0000c0f030fc0c0303c
noncomputable def c1206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd00fc703f130fc400f100ff303fc30ff300f1
noncomputable def c1206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1206tll c1206tlr
noncomputable def c1206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccfc20ff0b3fc230f080fc23c3f403c2c0f0b0fc2
noncomputable def c1206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cfc0f3cc3cf0cf3cc0cfc003c00cfc033c03cf
noncomputable def c1206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1206trl c1206trr
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1206t⟩
theorem c1206tll_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tll.values = true := by
  decide +kernel
theorem c1206tlr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tlr.values = true := by
  decide +kernel
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1206tll c1206tlr (by decide +kernel) c1206tll_closed c1206tlr_closed
theorem c1206trl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trl.values = true := by
  decide +kernel
theorem c1206trr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trr.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1206trl c1206trr (by decide +kernel) c1206trl_closed c1206trr_closed
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 6208319437
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c200cc00f03f00f100c3c3030f0cfd
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 6272319437
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fccc3f0f03c003f300fcfc0c0003c000c030303c0c0303c
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30830fdcc3f4f0fdc03c400fdc0ff0c3fc003c700fd
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c0fcc3fc2cff08003303f0b0fc200f0b03c230f08cfc2
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3f03cf30f3c33cfc033cc0cf0003f000f0033c03cf
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 7680319437
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c03c200f3c30fd003c40cf10fff400fc0c0f03f3c3cfc000303c0c00f303ffc00cfc
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 9024319437
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd03c433d3cf4cfd
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0f080c30f0cccf
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 9088319437
noncomputable def c1211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1211tll c1211tlr
noncomputable def c1211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3cf7f3d03c403d0cf40fd
noncomputable def c1211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0f0c0cf03083c2030cccf
noncomputable def c1211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1211trl c1211trr
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1211t⟩
theorem c1211tll_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tll.values = true := by
  decide +kernel
theorem c1211tlr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tlr.values = true := by
  decide +kernel
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1211tll c1211tlr (by decide +kernel) c1211tll_closed c1211tlr_closed
theorem c1211trl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211trl.values = true := by
  decide +kernel
theorem c1211trr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211trr.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1211trl c1211trr (by decide +kernel) c1211trl_closed c1211trr_closed
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 9216319437
noncomputable def c1212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1212tll c1212tlr
noncomputable def c1212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd030bcfd0ff4ffdfcf40fd03c433d3cf4cfd
noncomputable def c1212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0c3c0cf030c3c3003cccf
noncomputable def c1212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1212trl c1212trr
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1212t⟩
theorem c1212tll_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tll.values = true := by
  decide +kernel
theorem c1212tlr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tlr.values = true := by
  decide +kernel
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1212tll c1212tlr (by decide +kernel) c1212tll_closed c1212tlr_closed
theorem c1212trl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212trl.values = true := by
  decide +kernel
theorem c1212trr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212trr.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1212trl c1212trr (by decide +kernel) c1212trl_closed c1212trr_closed
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 9344319437
noncomputable def c1213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c1213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c1213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1213tll c1213tlr
noncomputable def c1213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3cf7f3d0cc40f10cf40fd
noncomputable def c1213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0f0c0cf03083c2030cccf
noncomputable def c1213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1213trl c1213trr
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1213t⟩
theorem c1213tll_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tll.values = true := by
  decide +kernel
theorem c1213tlr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tlr.values = true := by
  decide +kernel
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1213tll c1213tlr (by decide +kernel) c1213tll_closed c1213tlr_closed
theorem c1213trl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213trl.values = true := by
  decide +kernel
theorem c1213trr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213trr.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1213trl c1213trr (by decide +kernel) c1213trl_closed c1213trr_closed
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 9408319437
noncomputable def c1214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1214tll c1214tlr
noncomputable def c1214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd03c433d3cf4cfd
noncomputable def c1214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0f080c30f0cccf
noncomputable def c1214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1214trl c1214trr
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1214t⟩
theorem c1214tll_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tll.values = true := by
  decide +kernel
theorem c1214tlr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tlr.values = true := by
  decide +kernel
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1214tll c1214tlr (by decide +kernel) c1214tll_closed c1214tlr_closed
theorem c1214trl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214trl.values = true := by
  decide +kernel
theorem c1214trr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214trr.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1214trl c1214trr (by decide +kernel) c1214trl_closed c1214trr_closed
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 9472319437
noncomputable def c1215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1215tll c1215tlr
noncomputable def c1215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd3cf7f3d03c43f10cf40fd
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0f0c0cf03083c2030cccf
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1215t⟩
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tll.values = true := by
  decide +kernel
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215trl.values = true := by
  decide +kernel
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 9536319437
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3083fd3ff7ffd03f4cfd0cf4f3dfcf7cfd
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0f0c0cf000c303030cccf
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 9664319437
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd03c433d3cf4cfd
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0f080f30fccccf
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 9728319437
noncomputable def c1218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1218tll c1218tlr
noncomputable def c1218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3cf7f3d03c4c3d0cf40fd
noncomputable def c1218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0fcc0cf03083c203ccccf
noncomputable def c1218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1218trl c1218trr
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1218t⟩
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tll.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tlr.values = true := by
  decide +kernel
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218trl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218trl.values = true := by
  decide +kernel
theorem c1218trr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218trr.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1218trl c1218trr (by decide +kernel) c1218trl_closed c1218trr_closed
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 9856319437
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd030bcfd0ff4ffdfcf40fd00f433d3cf4cfd
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3c3c0cf03cc3f3303cccf
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 9984319437
noncomputable def c1220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c1220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1220tll c1220tlr
noncomputable def c1220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3cf7f3d03c43f10cf40fd
noncomputable def c1220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0fcc0cf03083c203ccccf
noncomputable def c1220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1220trl c1220trr
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1220t⟩
theorem c1220tll_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tll.values = true := by
  decide +kernel
theorem c1220tlr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tlr.values = true := by
  decide +kernel
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1220tll c1220tlr (by decide +kernel) c1220tll_closed c1220tlr_closed
theorem c1220trl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220trl.values = true := by
  decide +kernel
theorem c1220trr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220trr.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1220trl c1220trr (by decide +kernel) c1220trl_closed c1220trr_closed
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 10048319437
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3cf7f3d03c43f10cf40fd
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0fcc0cf03083c203ccccf
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 10112319437
noncomputable def c1222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1222tll c1222tlr
noncomputable def c1222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd03c433d3cf4cfd
noncomputable def c1222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0f080f30fccccf
noncomputable def c1222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1222trl c1222trr
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1222t⟩
theorem c1222tll_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tll.values = true := by
  decide +kernel
theorem c1222tlr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tlr.values = true := by
  decide +kernel
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1222tll c1222tlr (by decide +kernel) c1222tll_closed c1222tlr_closed
theorem c1222trl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222trl.values = true := by
  decide +kernel
theorem c1222trr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222trr.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1222trl c1222trr (by decide +kernel) c1222trl_closed c1222trr_closed
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 10176319437
noncomputable def c1223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1223tll c1223tlr
noncomputable def c1223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd03c433d3cf4cfd
noncomputable def c1223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0f080f30fccccf
noncomputable def c1223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1223trl c1223trr
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223tll_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tll.values = true := by
  decide +kernel
theorem c1223tlr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tlr.values = true := by
  decide +kernel
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1223tll c1223tlr (by decide +kernel) c1223tll_closed c1223tlr_closed
theorem c1223trl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trl.values = true := by
  decide +kernel
theorem c1223trr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trr.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1223trl c1223trr (by decide +kernel) c1223trl_closed c1223trr_closed
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 10243519437
noncomputable def c1224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc33f0c3cf0f00fcc3c03f000c3c3003c33f0
noncomputable def c1224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1224tll c1224tlr
noncomputable def c1224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3b3c23f0bfc23c0bf02f3f4302cc083c2
noncomputable def c1224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcf38fce3c3bf0e0f3bfce
noncomputable def c1224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1224trl c1224trr
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1224t⟩
theorem c1224tll_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tll.values = true := by
  decide +kernel
theorem c1224tlr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tlr.values = true := by
  decide +kernel
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1224tll c1224tlr (by decide +kernel) c1224tll_closed c1224tlr_closed
theorem c1224trl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trl.values = true := by
  decide +kernel
theorem c1224trr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trr.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1224trl c1224trr (by decide +kernel) c1224trl_closed c1224trr_closed
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 10246719437
noncomputable def c1225tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8e22000e6b3119800048c000c000e250d1480039ac8cd20000600068800048c00000000600d1480001804cd20000602299800048c
noncomputable def c1225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x229980035a5c63001ae3d0000000328101a2000d694d1c006b8f4002c01af6e00030d7b8d401a201ad3b238c006b8f4
noncomputable def c1225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3403895814572) c1225tll c1225tlr
noncomputable def c1225trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x688d7dc320000bdd4c080000d6eb1a01a235b98980000d7bad9345801afae6386006beb9c61801afae40000065302
noncomputable def c1225trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3188806b74f000c01add1cd14806b74f8e2201add3e38c0d6e6468e3035f70cb18c0d7dc32347035b991b18c0d6e646
noncomputable def c1225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900883536946) c1225trl c1225trr
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374099477925) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1af601ac0018000), (unpackWindows 11 3 5 0x18c6238c1a38c46714cf188c71101a268a40030000), c1225t⟩
theorem c1225tll_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tll.values = true := by
  decide +kernel
theorem c1225tlr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tlr.values = true := by
  decide +kernel
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3403895814572) c1225tll c1225tlr (by decide +kernel) c1225tll_closed c1225tlr_closed
theorem c1225trl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trl.values = true := by
  decide +kernel
theorem c1225trr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trr.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900883536946) c1225trl c1225trr (by decide +kernel) c1225trl_closed c1225trr_closed
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374099477925) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 10249919437
noncomputable def c1226tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fc0303c03fc30ff033fc303f030fc3f030000c0f03000fc3c3f0
noncomputable def c1226tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff033fc00ff303fc30ff330fc3c3f300fcfc0f000fc0c3f3f0fc
noncomputable def c1226tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c1226tlll c1226tllr
noncomputable def c1226tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1cfff0fffcffff0cffcf3ff00ffc3cff3f3fcc3ff03ffc
noncomputable def c1226tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f400020c3f730fd3c3f73ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c1226tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1226tlrl c1226tlrr
noncomputable def c1226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c1226tll c1226tlr
noncomputable def c1226trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f080fc200f0b03c230f0b3f023fc0bcf02c3c08cf020fc0bff02
noncomputable def c1226trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c383f0e03c3b0f0e33c38ffc2fff083fc233f0bcfc2cff08000e
noncomputable def c1226trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c1226trll c1226trlr
noncomputable def c1226trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3bcfcef0f380fcec3f3803cec0f3800ce3fc3bff0ec0338c3ce
noncomputable def c1226trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fc3cf0cf3f33cf00f3f03cfcff38ffcefff38c3cf
noncomputable def c1226trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1226trrl c1226trrr
noncomputable def c1226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1226trl c1226trr
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1226t⟩
theorem c1226tlll_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tlll.values = true := by
  decide +kernel
theorem c1226tllr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tllr.values = true := by
  decide +kernel
theorem c1226tll_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c1226tlll c1226tllr (by decide +kernel) c1226tlll_closed c1226tllr_closed
theorem c1226tlrl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tlrl.values = true := by
  decide +kernel
theorem c1226tlrr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tlrr.values = true := by
  decide +kernel
theorem c1226tlr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1226tlrl c1226tlrr (by decide +kernel) c1226tlrl_closed c1226tlrr_closed
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c1226tll c1226tlr (by decide +kernel) c1226tll_closed c1226tlr_closed
theorem c1226trll_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226trll.values = true := by
  decide +kernel
theorem c1226trlr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226trlr.values = true := by
  decide +kernel
theorem c1226trl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c1226trll c1226trlr (by decide +kernel) c1226trll_closed c1226trlr_closed
theorem c1226trrl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226trrl.values = true := by
  decide +kernel
theorem c1226trrr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226trrr.values = true := by
  decide +kernel
theorem c1226trr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1226trrl c1226trrr (by decide +kernel) c1226trrl_closed c1226trrr_closed
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1226trl c1226trr (by decide +kernel) c1226trl_closed c1226trr_closed
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 10265919437
noncomputable def c1227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c03f0ffc3f3000c3c300cc00f0
noncomputable def c1227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc3cf3f3c03f3cfc
noncomputable def c1227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1227tll c1227tlr
noncomputable def c1227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080020c08ffd0fc4cfdf3f7ffd
noncomputable def c1227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0e303bc0e0c3bf0e
noncomputable def c1227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1227trl c1227trr
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227tll_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tll.values = true := by
  decide +kernel
theorem c1227tlr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tlr.values = true := by
  decide +kernel
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1227tll c1227tlr (by decide +kernel) c1227tll_closed c1227tlr_closed
theorem c1227trl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227trl.values = true := by
  decide +kernel
theorem c1227trr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227trr.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1227trl c1227trr (by decide +kernel) c1227trl_closed c1227trr_closed
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
