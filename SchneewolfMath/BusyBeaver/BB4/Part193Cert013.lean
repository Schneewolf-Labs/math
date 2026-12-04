import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1149M : Machine 4 := unpackMachine4 3393879297
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc0c40f1c3c4cccf330c0c00c3c30f030031
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03cff2ffcb033f3c83f203cb0f233cb3f2
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 3457767297
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80f1c3c7ccc00c0c0c3330031
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33f0cfff20fcb3f23fcb033
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 3585775297
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43cdf33003103c40ccc333cf000c0cf03030ccc
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cff2ffcb033c3c83f23f37fcd03cb3f2
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 3585783297
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd03c70f10034cccf333cf000c0cf03030031
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3f23fcbff203cb0f2cf34fcdff343f2
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 3585799297
noncomputable def c1153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf3030cccc33033cc0c3c330f0000c000f0c03c3300c
noncomputable def c1153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f37c3f100037000d00fc703f1c00c400f1c03c4c3f1
noncomputable def c1153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1153tll c1153tlr
noncomputable def c1153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff2f3fcbc3f203fcb0ff200fcb03f2f0f34c0f2f03c8c3f2
noncomputable def c1153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c00cfc033cc0cf000ccc033cffc8fff2fffc8c00f
noncomputable def c1153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1153trl c1153trr
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1153t⟩
theorem c1153tll_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tll.values = true := by
  decide +kernel
theorem c1153tlr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tlr.values = true := by
  decide +kernel
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1153tll c1153tlr (by decide +kernel) c1153tll_closed c1153tlr_closed
theorem c1153trl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153trl.values = true := by
  decide +kernel
theorem c1153trr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153trr.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1153trl c1153trr (by decide +kernel) c1153trl_closed c1153trr_closed
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 3585839297
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x53a04b613014ee3ed84c000f6c7db00f0e80096c0053a0c7db0014ee31f6c0000f678e0500038003814000f648e05000036cf1800000000060000036c91803c3a000205000036cfa1c
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78012db7500298fb6dd414d012d9d93c1496db0f4f057db6c3d05358fb6767b050000c253c1496db09400059e32810000000ca04000592328100018fb6c74f057db6c25
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032134328961) c1154tll c1154tlr
noncomputable def c1154trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e0000143c07836c950f8760000120c00a25b3eea0029f6cfba80007db64830000f194e08000006538200009194e0bb055b18c7dec14db631f7b050318c7dec158c631f40780005eaa
noncomputable def c1154trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3a5b67c30001f6d9f4c00a25b6d3fa7616c7d4de9d8631f5370029f6db4fe9d86318faba76000254de9d80318faba7600063eac07836d8faba7616c63eae9d8031f537
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32269726991) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4055791406205) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x18c7ed8f831fc6316c6018c36d80031f6d92db36cfc7da04b5b648009b3c7648c0018000), (unpackWindows 7 3 5 0xa74f0e8014a76003c00038000), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032134328961) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trl.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trr.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32269726991) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4055791406205) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 3585855297
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403103c70f13030ccc00c0cf0f3c3ccc
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb033c3c83f23ff7ffd03cb3f2
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 3585879297
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdc3c403103c703d33300ccc333cf000c0cf03033ccc
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c00fc0ccc33c03f3f23fcb0f2fff40f20fcbff2
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 3585911297
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff400f1fcf330031c00f430cc0cf3330f0000c030f0cc030f3cc
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cffffc8c0333003c3ff2cffc803f2303cbc0f203fc8fff2
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 3585919297
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3e73f6c00000d9fdb40003cf3f6c00000dbbe870f0e80096c0000f7cfdb00003dd23814000f3fb6050f0e80008140000000060000036e9180000e000e050003e7ed814
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c1496cf3f4f057db3cfd05353fb677414d67ed9dd01e004b6fd4f0525b7ca53c15f6df2940004fed2810000000ca040005d2328100019fb6e7414d012d9dd
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032134328961) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7836e950f01e0d9e7eac0007db748301e00017aaa1d8000048301e0000143c000006538200009194e08f055f39cfd3c14dbe73f4f054f39cfd3c159ce73f40007da5382
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2896cffac00a7db3feb002896df4fc00a7db7d3f000e96ddf0c0784f3f53701e17cfd4dc0786739fab01e13ce7eac0785f39fab01e0d9fd4dc078673f537
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32269901739) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032191450365) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x673fbe7f3cfdb3fe739be733ce5b7cb679fb6e96dfed9a5b3cfdb3fb4096b6e90013748c0018000), (unpackWindows 5 3 5 0x1e1d002803c00038000), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032134328961) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32269901739) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032191450365) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 3652967297
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40f203c70f133c4cccf3300cc00c0c0cc330031
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cfceff3b033ffc83ce0fcb3f23fcb3ce
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 3672167297
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3a5b06b9000e96cdae40004db02810000000ca0400041b02813baa0025ae4003c1b0714000f36c1c50003800371400000000600eea8000714000e96c1c50ee50000281
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1dcd83670c077366d9c3755c000120c077000050f01dc04b670c000366d81e01dc0016aa80003605382000f36cdae400000653820000d836078077012d856
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008416441) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9b6706cd2d9cdb0836096c1b36b60d025a00240018000), (unpackWindows 4 3 5 0x3baa03b80038000), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008416441) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 3684967297
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0f133c7cf1f33003100c0c0c33300f1
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cffefffb033ffc83fe0fcb3f23fcb3fe
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 3713767297
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c40f1c3c4ccc00c0c0cf033ccc
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2c0cf3f233cbcf20fc8ff2
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 3777775297
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43cc3f33fcc0330ccc00c000c3033ccc
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2cf340f2c3cb0cdc3c400d03343cd
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccf3f3cc3f3c0cc0f33fcbff200cf0f3
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfffcc00fc03f0cf
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 3777903297
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4f3ccfcf3300313c333f0cc000c3300c0c33033cc
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2003f700fd303cbc3f1f03c403f130fc7003d
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20ffcb3ff23ffcbf3f20cfcb33f23cfc80ff2
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cff033c03cf30f3fc00f0c3cf30f33003cc0cf
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 3905775297
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2000f3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 3969775297
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c70f13030ccc00c0c300033ccc
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2000f0030fcb3f200c80f2c3c8ff2
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 4033775297
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2000f3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 4097775297
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2000f3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 4225775297
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f10033700f1fc33000f1303c430cccc3303030000c3003000030f0cc
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f3cfcbf3f20000fc3f20cfcb03f2c00c803f230fcb33f2
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 4353775297
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c4ccc00c0c300033ccc
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2000f3f200cb0320fc8ff2
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 4417775297
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103370cd3333ccc00c0c3000300f1
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03003f00f000f003cfc8ff2ffc8c03
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 4545775297
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff200cf3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 4673775297
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffc803330c83f23337ccd00cb3f2
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 4737775297
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334ccc00c0c300033ccc
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33f0cfff20fcb3f23fc8033
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 4929775297
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff200cf3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 4993775297
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337ccc03c70f13033c0c00c0c300030ccc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cff2ffc8033f3c83f203cb0f233cb3f2
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 3905783297
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 3969783297
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 4033783297
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 4097783297
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2000f0030fcb3f200c80f2c3c8ff2
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 4225783297
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3f23fcbff203cb0f23337ccd00c83f2
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 4353783297
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400d03c70f1c034cccf333c3000c0c303030031
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00fcfc8ff2ffc80f2c3c8c32f334032f0c83f2
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 4417783297
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c80cdc3c400dc337ccc00c4c0c00c0c3033300f1
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00c00fc03fff2c00f3f2c3c83f23fc8c03
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 4545783297
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f200c80f2c3cb3f2
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 4673783297
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00fcfc8ff2ffc80f2c3c80323337ccd30c83f2
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 4737783297
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03330cfc33cfc8ff203cb0f20fcbff2
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 4865783297
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3370f100c40f10034c0c3330cf000c0c30f3c3ccc
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00fcfc8ff2ffc80f2c3cbfcdcf34fcd00c83f2
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 4993783297
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd033403103c70f1f030ccc00c0c303033ccc
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3f23fcbff233cbcf200c80f2c3c83f2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 3844991297
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc800ecfc80320fc8ff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 3851391297
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc800ecfc80320fc8ff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 3860991297
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c400cd003c700f1303c730cc3c3303030000c300300c333f0cc
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f3cfcbf3f20003bc3f20cfcb03f2c00c803f230fcb33f2
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 3867391297
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2003b3f2c0c83f23fcb0cdc3c40cdf33003030c0ccc03c4032
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 3876991297
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc803ecfc80320fc8ff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 3880191297
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f130340cdf330c3100c0c3033300f1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f80fec3f8ff2c0c83f2cfcbff2
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 3883391297
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd3333ccc00c0c30f0c00f1
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc803ec0fb3f200c8c320fc8ff2
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 3892991297
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330ff0ffc0cccc3c03f000c0c3003c33f0
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373f13fc7ff103c70f1cf30fccff303f1
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb3f23fcbff2ff340320f373cd3f343f2
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3ffbffec3f83fecffb00f
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 3896191297
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc803ecfc80320fc8ff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 3841799297
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc800fcfc80320fc8ff203340f1c3c4ccc00c0c30f3330cd
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 3867415297
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0xc5c885d60f61d281d23170d87583c80748c5cf61d60f203172210000d874a000001c00000d2140000000000000c00748c1c0000003000000007d17580c0000001d17580d214
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x187d17581d000000000003140400000117580c50100748c0000036074748c5c361f448740001d27583d87cc000001c361f45d680000073d87d175a0748c5cf61f44874
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 128093108182832) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x361f45a1e0000000000c51c08000001d6031470200000061f45a1c0923172183d87588500000760f61f452401d23187583d85d48c5c800361d621401d230000000702
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x123172183d87d4470001d2000000303c000749f45d60c0f48c5c800361f511cc5c850000360a7e48c5c800360a854923172183d82a15200748c61f45d5d88c5c851d60f60a7e
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 66067913246) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924372353353) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 6 0x60f61f00361f60f61d00361d61f45d3d87580d87587d17587583d80000d83d87d10d87d161d60f45d603000003000000), (unpackWindows 6 4 6 0x1d23170001d200748c48c5c8000007000000), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 128093108182832) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 66067913246) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 3) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924372353353) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 3893015297
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b10000dc740765573aa00000000ca040002e23281000e000d850003ae23614000000006018838000180000155c4600076006eaa0
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d955c503cec43aab9c63b113aae718076000040f00011194e080003aab89e000eb9d56c4ec4000038200000194e080004eab89e
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954029489) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x173a8dd5aae755c40374eab7556b88c0018000), (unpackWindows 4 3 5 0x1d876200038000), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954029489) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 3905823297
noncomputable def c1201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330f30cfcc30330c000c03030c0033330c
noncomputable def c1201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033700f100337c33100cc7033130cc400f1
noncomputable def c1201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1201tll c1201tlr
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003cc0c3f030fc3f2c0fc8c3f20000ffcf2cf3c8fcf2f33c80cf2c33c8ccf20f3c803f2
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1201t⟩
theorem c1201tll_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tll.values = true := by
  decide +kernel
theorem c1201tlr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tlr.values = true := by
  decide +kernel
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1201tll c1201tlr (by decide +kernel) c1201tll_closed c1201tlr_closed
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 3969823297
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cccc333330c3cc33f30c3c033f00c000c03030cc030330c
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc033400f1c03c7000dc0cc4c331300c7c03100cc7c331
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1202tll c1202tlr
noncomputable def c1202trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf20f3c80cf2c33c8ccf2cc3c8f0f2303cbc0f20c3cbf0f2
noncomputable def c1202trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c33003cc003f000cc0c3c0fc8c3f23f3cbfcf200fcbc3f2
noncomputable def c1202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1202trl c1202trr
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202trl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202trl.values = true := by
  decide +kernel
theorem c1202trr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202trr.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1202trl c1202trr (by decide +kernel) c1202trl_closed c1202trr_closed
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 4097823297
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc333f30c0c333330c000c030300cc30f30c
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800cdc033400f1c0cc4c331f0cc700f1
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1203tll c1203tlr
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003fc0c3c003fc3f2c0fc8c3f23030ffcf2cf3c8fcf2f33c80cf2c33c8ccf20f3c803f2
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 4225823297
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b90000e4740002e0b91d000105c8a0407680727540000000ca040002e52281000f05c16e0003ae5271401da01c16e0003800371400000000601c838000180000f05c9c50003ae505b8
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dd282e12c077417284b01dc382e12c077000040f3b5c000e12c0772e0b84b00012914e0800000653820000b914e080038e0b935000105ca4740770072aa13b900000e080038e556ba
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77642013) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb94a0b900725ca105c00384a0b5c16382c0018000), (unpackWindows 5 3 5 0xee01da77200038000), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77642013) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 4353823297
noncomputable def c1205tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d738426e0eb580039b801d708426e0003c210614000000006018838000180000e000d850003ce10614
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x109c2074ec4000381d00013842074000421028101d709c26e007580706540000000ca040004e10281
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31556307384) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d601b96c8000006538200010814e08003ce1382d000e39c20b4075807382d000f084e0b4ec40000382
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d909c1d0c0764e1074301d839c1d0ceb60003743000f38396c80038e155b201d8000103c0764210743
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008788914) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675845281) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2709c21300e709c07384e10842001c00018000), (unpackWindows 5 3 5 0xec01d676200038000), c1205t⟩
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tll.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31556307384) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008788914) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675845281) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 4865823297
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b90000e4740002e2b91d000115c8a0407680727540000000ca040002e52281000f15c56e0003ae5271401da01c56e0003800371400000000601c838000180000f15c9c50003ae515b8
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dd28ae32c07745728cb01dc38ae32c077000040f3b5c000e32c0772e2b8cb00012914e0800000653820000b914e080038e2b935000115ca4740770072aa13b900000e080038e556ba
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77773085) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb94a2b900725ca315c4038ca2b5c5638ac0018000), (unpackWindows 5 3 5 0xee01da77200038000), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77773085) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 4993823297
noncomputable def c1207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccfcc3030cccc333330c000c030300cc30f30c
noncomputable def c1207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30032c03c400cdc0337c33100cc7033130cc400f1
noncomputable def c1207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c1207tll c1207tlr
noncomputable def c1207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f23f3cbfcf200fc83cf2c33c8ccf2f33cb3cf2
noncomputable def c1207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f303cfc0f33003cf3f2f0fc833f2ccfcbf3f2
noncomputable def c1207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1207trl c1207trr
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1207t⟩
theorem c1207tll_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tll.values = true := by
  decide +kernel
theorem c1207tlr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tlr.values = true := by
  decide +kernel
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c1207tll c1207tlr (by decide +kernel) c1207tll_closed c1207tlr_closed
theorem c1207trl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trl.values = true := by
  decide +kernel
theorem c1207trr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trr.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1207trl c1207trr (by decide +kernel) c1207trl_closed c1207trr_closed
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 3845031297
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xaa30d5d5c2a8dfcf570ba7d5fcda2c973d5f60a27d5fcda074c357570007d5fb97284400d530b2a003a15001c00ca140000000c0081c00030029100354c2c955d5f60
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2cab3d588da2cd5f6a5401d5d604d1ca0d57116aa0355c45b2a5756234a2000cc1da080033076cab57e8cc00e5757e0003b3d5f80000003140400357d739
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 33386460528) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xb2acdc8e8a8b35625aa00755c4ca8728331122aa80cc448aca95723a20007d71c0a8200007020000c51c0801f3d60c5aa87f372747b9fcdc9d2880001c08003580e1e
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2aa33d6c7f1eecf5b1feaa15d6c7f1ca000203eaa000080f1ee575b1feeb0356ad6a2c7f3ab5801f3731baaa87da9ec87b9f6a7b2a2c0d5ab5aeb1fcead6
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 200577263018) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 200577374869) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0xcf55757f3d5f0d5003000), (unpackWindows 10 2 6 0x1eebaca2cb2aaa81caa08288007000), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 33386460528) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 200577263018) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 200577374869) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 3848231297
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xef000739d80001b04e7385401e1d000039d806e1d000139d8dc19b000009a000000000001803c1870000018000007000038140001b00e73854
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1804e73ad9dc18a0000044d0001800e73ad90000700e73b3d0000000003281dc18a0000040d01e0c00003b1d0001b04e73b3d
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3775278823896) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x700e767c206e0c00008daa000f000076eb20037000276eb20000000065382000f000073b750037000273b7501e0c00000382000001ce76c1e
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3700027364f000f00000060f003700007364f000009ce75de206e0c0000354e06e0c0001354e000001ce75de2000009ce76c6e
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 116046391234) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 120997818743661) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x4e7300e730027300073000130000300000), (unpackWindows 7 4 5 0x1b00370000f006e0c01e0c0000700000), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 3) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 3) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 3) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3775278823896) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 3) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 3) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 3) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 116046391234) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 3) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 120997818743661) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 3851431297
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf303fcc0c3333ff03ffc330cc3cfc033f0ccfc030f0000c03030cc3c03ff0
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32c00c83fcdc3f34cfcdcff3703cd30f3700cdc03c400cd00f340fcd
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff200038c3f200fcb03f203fc8cf320fcc80f32c0cc8c332c3ccb3f32
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc00f03f3b0fce3033f00ce00f38cf0e03c3b0f0e0033b03ce
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 3861031297
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b10000e07400000032810001090ca0588abdef7c03b2e37bdf00075bdef7c03b2ef7bdf000758def7c03b2e000df00075806f7c0000e000d8500000000180620e00006000003e12180000f090d85188a8def7c0
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x763e1240f3b10f7c2b28076000040f000e37c16c80760070ba201d8f7c2e88003bdf05b200012194e08ec4000038200000194e08076006f85d000ef7be0b4ec43def85501d8f7be1740003df091e
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954136621) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x7c24f7c1ef78def00df090c0018000), (unpackWindows 4 3 5 0x1d876200038000), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954136621) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 3867431297
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b10000e0740003def81d000ef7c2b20003c2af7c0000ef855f000000003281000ef7bdf00075806f7c0000e37bdf0000380036140000000060188380001803b2e000df00003d5ef7c0
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe37c16c8076000040f0000f7c247800042b03820000f848e080760070ba20000f7c0e08ec4000038200000194e080038def82d00010abe0740003e1581d01d801be17400055f0382
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90109981) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e157be10abeaf7bdef1bde01bc0018000), (unpackWindows 4 3 5 0x1d876200038000), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90109981) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 3877031297
noncomputable def c1213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f00ffc33ff0cc3c033f0000c030300c3c333f0
noncomputable def c1213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd00f3703cd30f3400cdcc33000f1c03c700cd
noncomputable def c1213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1213tll c1213tlr
noncomputable def c1213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f32c0cc8c33203ccb003233f343fcdcff340332
noncomputable def c1213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f03cfb0f3e33cfb03f20fccb3f3200fc8c3f2
noncomputable def c1213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1213trl c1213trr
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1213t⟩
theorem c1213tll_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tll.values = true := by
  decide +kernel
theorem c1213tlr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tlr.values = true := by
  decide +kernel
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1213tll c1213tlr (by decide +kernel) c1213tll_closed c1213tlr_closed
theorem c1213trl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213trl.values = true := by
  decide +kernel
theorem c1213trr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213trr.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1213trl c1213trr (by decide +kernel) c1213trl_closed c1213trr_closed
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 3880231297
noncomputable def c1214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c40f1f330fccff30ff0ffc0cf000c0c30f3c0ccc
noncomputable def c1214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3337ccd0f34c0d0334ff133c7cf1ffc70cd
noncomputable def c1214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1214tll c1214tlr
noncomputable def c1214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f833e3fcbff200fbf320fcb33200c83323ccb3f2
noncomputable def c1214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cffefffb00fc3f83fe3cfbf3e03fb3fe
noncomputable def c1214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1214trl c1214trr
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214tll_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tll.values = true := by
  decide +kernel
theorem c1214tlr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tlr.values = true := by
  decide +kernel
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1214tll c1214tlr (by decide +kernel) c1214tll_closed c1214tlr_closed
theorem c1214trl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214trl.values = true := by
  decide +kernel
theorem c1214trr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214trr.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1214trl c1214trr (by decide +kernel) c1214trl_closed c1214trr_closed
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
