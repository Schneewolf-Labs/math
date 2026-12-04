import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1094M : Machine 4 := unpackMachine4 4552703217
noncomputable def c1094tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x39355145145e0e4d50000d1783935400d145e0e4d50d14517839354345e4560e4d5451791580000000000c00e1c9000003003935400de4560e4d579179158
noncomputable def c1094tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1e345e5a13974e1c00037894739d0de5a1390001d179684e400000000c50139354379145e0e4d545e451781ce2800001404e74e0037961d
noncomputable def c1094tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251605510541688) c1094tlll c1094tllr
noncomputable def c1094tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x233930d145e551ce4c00d17956339300345e551ce4c3451795401ce7917964d1e338345e593401ce4517964d1e339145e593478ce7917964d
noncomputable def c1094tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x79631b611ce4d17917956339345e45e5500001630c6d8473930de45e558ce4d14517954739379145e558ce4de451795633930de45e55
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127076356349525) c1094tlrl c1094tlrr
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1984494540365) c1094tll c1094tlr
noncomputable def c1094trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0xc51c0801d845e58c851ce6117963214e74e00000702007603796321473980de58c8500739e58c6d84001879630c6d0006037963214001845e58c85
noncomputable def c1094trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1ce45e5933200739e58c4cc801ce0de593321e33837964cc800007968581e00001631b1c0801ce00000a0e00001631b607801ce00015d2a
noncomputable def c1094trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 818333442) c1094trll c1094trlr
noncomputable def c1094trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x73930037955b0001c0003385c73930de595331ce4d179654cdd387000009030001d631b8ce801ce796858760001de5a16238739d00000e17
noncomputable def c1094trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1e379630e6f8ce4de45e556c000758c30e6f0001de58c39be33934517955b1ce4c345e556e33930d17955b1ce4d145e556c73937917955b
noncomputable def c1094trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 619656410273115) c1094trrl c1094trrr
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132827331269426) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32101309281) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x79179145e0d17800de45e58379645e4437917914514510d14400d179631630c0000c0000), (unpackWindows 10 3 6 0x78c739d8ce4c73931e338e74e00739d3870001c0000), c1094t⟩
theorem c1094tlll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlll.values = true := by
  decide +kernel
theorem c1094tllr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tllr.values = true := by
  decide +kernel
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251605510541688) c1094tlll c1094tllr (by decide +kernel) c1094tlll_closed c1094tllr_closed
theorem c1094tlrl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlrl.values = true := by
  decide +kernel
theorem c1094tlrr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlrr.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127076356349525) c1094tlrl c1094tlrr (by decide +kernel) c1094tlrl_closed c1094tlrr_closed
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1984494540365) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trll.values = true := by
  decide +kernel
theorem c1094trlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trlr.values = true := by
  decide +kernel
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 818333442) c1094trll c1094trlr (by decide +kernel) c1094trll_closed c1094trlr_closed
theorem c1094trrl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trrl.values = true := by
  decide +kernel
theorem c1094trrr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trrr.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 619656410273115) c1094trrl c1094trrr (by decide +kernel) c1094trrl_closed c1094trrr_closed
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132827331269426) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32101309281) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 4552711217
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcbccdc0c80f203c70f100c3c3000c4ccd
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff0e30ccc0f0c3b30e3fcbff2c038f0e
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 4552719217
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcbccdc0c80f203c70f100c3c3000c4ccd
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f30f3c3ff0f30ccc0f3fcbff2c03830f
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 4552743217
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c80f233f703df0f7cfdc3c7c3103c403100c3c3030c403d
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc33333bcce303f00e0338ff20fcb3f2ffcb0ce
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 4552751217
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2f3f703203c80f1c3c403100c3c30c0c4cfd
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0fffcb00e0fcb3f23fcbc0e
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 4552759217
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbcfdc0c80f203c70f100c3c3000c4cfd
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c33
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 4552783217
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c3000c70f1
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ceffcb00ec33b3f203cb0f20fc8ff2
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc0f3f3bfce30ccccf
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 4552791217
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f233f7cfdc0cb0f103f403100c3c3003c70fd
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c33303c3cecf3bff2cfc8ff2c038fce
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 4616655217
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb03203cb0f203c70f100c0031f0c700d
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333ccce3fcbff2c03bcce
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 4616695217
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd3003400cd033c400f1c03c70cf1c00c43330cccc33030000c0303000cc0f031
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ccfcc33c3ccfcc03f30cecc0cc30cf30c38c3f230038c0f233334c03200fc830ce
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 4616775217
noncomputable def c1104tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4cff00ffc33ff0cc3c0c3f0000c0c0f00c3c00ff0
noncomputable def c1104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff7003d300f700fd03fc43ff1003c433f1ccfc73ff1
noncomputable def c1104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1104tll c1104tlr
noncomputable def c1104trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033803f203fc8c00e33ff4c03230ff40ffdc3ff4c0f2
noncomputable def c1104trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc03c30cf0cf3ccfcecc338c3ce03f3b3033
noncomputable def c1104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1104trl c1104trr
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1104t⟩
theorem c1104tll_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tll.values = true := by
  decide +kernel
theorem c1104tlr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tlr.values = true := by
  decide +kernel
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1104tll c1104tlr (by decide +kernel) c1104tll_closed c1104tlr_closed
theorem c1104trl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104trl.values = true := by
  decide +kernel
theorem c1104trr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104trr.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1104trl c1104trr (by decide +kernel) c1104trl_closed c1104trr_closed
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 4680647217
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c80f2c3cb0f100c003103c7032
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333cc333fcbff2c03bc33
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 4744647217
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3cb0f100c003103c7032
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333cc333fcbff2c03bc33
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 4872647237
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203c70f1c0cb0cc00c000c0330031
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333fff20fcb3f23fcb00e
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 4872647277
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3c703203c803100c00ccc3300f1
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333c00ecfc8ff2ffcb00e
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 4872647297
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8032c0c80f200c40f100c00ccc3330f1
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf003cc0f333f00ecfc8ff2ffc8c33
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 4872647477
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb0f1c0c80f200c703100c00fcc3f00f1
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0fffcb00e0fcb3f23fc8c0e
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 4872647497
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3c703203c803100c00fcc3f00f1
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00ecfc8ff2ffc8c33
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 4872647577
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3c703203c803100c00fcc3f00f1
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00ecfc8ff2ffc8c33
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 4936695217
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd033c70cf1303370031003c43330000c00330cccc300f1
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccfcf33f300f0c33f30cf30038c30e303c803f230fcb3033
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 4936775217
noncomputable def c1114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff003fc0cff00ffc033f0000c0c0f030fc333f0
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdcffc7003dc03f40ff1003c433f1ccfc43ff1
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1114tll c1114tlr
noncomputable def c1114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e303c803f203fc8cffdc0ff40ffdc3ff4c032
noncomputable def c1114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3f303330f380fce33f3b300f
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1114t⟩
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tll.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlr.values = true := by
  decide +kernel
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trl.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trr.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 5000655217
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0c80f2c3cb0f100c003103c400d
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333c0ce3fcbff2c03b0ce
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 5000695217
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0337000d003343cf1033c70cf1cf3c430f1003c700f130cc00030300c00330c00c730f1
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f30cf0f33f300f30f3b30330c33cc0ce30038c30e00fcb0ccd300c8c0f230fc803ce
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 5000775217
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ff700fd00ff73ff103fc43ff1c00f433f1c00c400f103fc00030303c0c3f033fc333f1
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0c33c33cfcc0cc0fce33f3b300f303380ff230038c0f2c3ff4c03200fc8c3ce
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 5064647217
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fcb0f100c003103c7032
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc33ffc800ec038c0f
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 3915847217
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc80320fcb3f2c3c4cf100c303003c7cf1
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ffce300cccf0f3b3cec0380cec338fce
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 3979847217
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb03233cb0f100c303103c4032
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333f00ecfc8ff2ffc8c03
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 4235847297
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c40320fc80f1c3c400c00c3030c030cf1
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38003300c3cecf380ce003b00ec338fce
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 4235847337
noncomputable def c1122tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f10c3c400f1c03c4c0f1f00c0000c000c30030300c3000c
noncomputable def c1122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc8c3f2f0fc833f2c00c803f23c3c7f0f1000cb03f2
noncomputable def c1122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1122tll c1122tlr
noncomputable def c1122trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cec0f3b00ce3033bc0ce3003bc00efcfc8000ec003800ce
noncomputable def c1122trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c30cfcc33cf0cf3cf3bf3cef0f3833ceccf383003
noncomputable def c1122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1122trl c1122trr
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1122t⟩
theorem c1122tll_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tll.values = true := by
  decide +kernel
theorem c1122tlr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tlr.values = true := by
  decide +kernel
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1122tll c1122tlr (by decide +kernel) c1122tll_closed c1122tlr_closed
theorem c1122trl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122trl.values = true := by
  decide +kernel
theorem c1122trr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122trr.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1122trl c1122trr (by decide +kernel) c1122trl_closed c1122trr_closed
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 4235847357
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2c0cb0f100c80f2f0c703130c700c00c000c00c40f1
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303fcce300fc0fc33b00e033bff2cfc8ff20038cce
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 4235847537
noncomputable def c1124tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc433f1c0fc700f100fc4c3f1c00f3c0f0000f300f0000c000f0303c000f1
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff20ffcb0ff2f0fc80ff233fc803f2c0fc800323cfc7f3f1c00c8c3f2
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1124tll c1124tlr
noncomputable def c1124trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f380fcec0f3bc0ce00f38c3cec0338c00e00338000e3ffcbfff2c0038c0ce
noncomputable def c1124trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cf0c33f30cfccf3cffcefff383fce33f3bcfcecff383003
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1124t⟩
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tll.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlr.values = true := by
  decide +kernel
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trl.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trr.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 4235847557
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbcf100c83f203c70f100c003cc0f0cf1
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cfceff38c03c3383ce003b00e033b3ce
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 4299895217
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f13c3c4c0f1f03c430f1f00c000f1000c30030300c300f1
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc8c3f2f0fc833f2c00c803f200037000d000cb03f2
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cec0f3b00ce3033bc0ce3003bc00efcfc8000ec003800ce
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c30cfcc33cf0cf3cf3bf3cef0f3833ceccf383003
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 4299975217
noncomputable def c1127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc4f3f1f0fc703f130fc433f1c03c7c0f0003c700f0000c000f0303c003f1
noncomputable def c1127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff20ffcb0ff2f0fc80ff233fc803f2c0fc80032000f7003dc00c8c3f2
noncomputable def c1127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1127tll c1127tlr
noncomputable def c1127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f380fcec0f3bc0ce00f38c3cec0338c00e00338000e3ffcbfff2c0038c0ce
noncomputable def c1127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cf0c33f30cfccf3cffcefff383fce33f3bcfcecff383003
noncomputable def c1127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c1127trl c1127trr
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1127t⟩
theorem c1127tll_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tll.values = true := by
  decide +kernel
theorem c1127tlr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tlr.values = true := by
  decide +kernel
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1127tll c1127tlr (by decide +kernel) c1127tll_closed c1127tlr_closed
theorem c1127trl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trl.values = true := by
  decide +kernel
theorem c1127trr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trr.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c1127trl c1127trr (by decide +kernel) c1127trl_closed c1127trr_closed
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 4555863217
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf33403203c70f100c3c3000c700d
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf3fcbff2c3c83f2cfcb00e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 4555871217
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccfffcb3f23fcb00e00c8ccdf3340f100c3c30c3c43f2
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 4555879217
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333f00e3fcbff230cc3f2f334032c3c4030f0c00f133373f2
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 4555911217
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8032c0c80f2c3c4ccd00c3c3003c7ccd
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff0e30ccc0f0c3b30e3fcbff2c038f0e
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 4555919217
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8032c0c80f2c3c4ccd00c3c3003c7ccd
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f30f3c3ff0f30ccc0f3fcbff2c03830f
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 4555943217
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0f4cfdf3f40f100c3c30f0c70f1
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff338c33333f00ecfc8ff2ffc8cce
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 4555951217
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbcfd00cb0f100c3c3003c4cfd
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333f00ecfc8ff2ffcbc0e
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 4555959217
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbcfd00cb0f100c3c3003c4cfd
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333f00ecfc8ff2ffc8c33
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 4555983217
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbffd00cb3fdf3f43fd3ff7ff1cfc4ff1c3c4030f0c00f10fc4cfd
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf30ccfceff38ccf0f380cec33800e3fcbff2c03b3ce
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 4555991217
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc80320fcb3f2c3c4cfd00c3c3003c7cfd
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ffce30ccccf0f3b3cec0380cec338fce
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 4555999217
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc80320fcb3f2c3c4cfd00c3c3003c7cfd
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30ccccfc0380cec33bccf
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 4619847217
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf333bff2c03bccecfc80320fc80f100c3c31c3c4ff2
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 4875847357
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f310f333cc00c00ccc330331
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf20fcb3f203cb0f2c0c8332ccc8cf2
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce30ccccef3383cecc380ce003b00e0c3b0ce
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f33ccff3303ff0f
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 4875847537
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff1f3fc43ff1c3fc700f103fc4cff1c03f3c3f0003f303f0000c003f030fc000f1
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc8fff2f3fcb0ff233fc83ff2f0fcb03f230fcb0032fffc4003200fc80ff2
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcec3f38cfcef0f3b03ce30f380fcef033b00ce30338c00e0003b000e0033803ce
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf0ff3cf3cffcf3f3fcf0cf3c30cfcc33fffcecff38ffce0c0cf33cf
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 4875847557
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fc80323fc7ff10fcb0f10fc70fc00c00fc03c73f1
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccfff38c33f33c3cecf380ce003b00ec338fce
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 4939895217
noncomputable def c1143tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x133135215213001d41485464a0e2935215213040a4d485484c0058e521519280000000000c0001d00095192801d40025464a001d052151928
noncomputable def c1143tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5a15196ce4a4de0002541d3137800095074740a0002541d40a4c025485e13313009521780000000031405d40a0002541d
noncomputable def c1143tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 249120997843320) c1143tlll c1143tllr
noncomputable def c1143tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3133095215135d40a2548544d2933095215135638a2548544d0007495198d040007854663410007615198d04740a2548544d
noncomputable def c1143tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xc51c08a4de000007023137800001c08c4cc8548544d1d02a15215135d40a8548544d2933215215134740a00000702
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 390921569457229) c1143tlrl c1143tlrr
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30690140993) c1143tll c1143tlr
noncomputable def c1143trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2933095214d49638a254853527502895214d48a4cc000253520000146635879638a000253527502800094d48c4cc00025352
noncomputable def c1143trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x163948542998058e00950a6601d4002542998c4cc8548535258e2a15214d49d40a854853522933215214d4800005196dd5a
noncomputable def c1143trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 216381077869394) c1143trll c1143trlr
noncomputable def c1143trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x40a4c0000789c00070000d01738a4c0000789d02870000090300001466359d8001625464e8e0005a15193a39378700000903
noncomputable def c1143trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4cc4d4854321ce29352150c8740a4d4854321d029300950c8700074951941bc001d8546506f38a4c0254321d331300950c87
noncomputable def c1143trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 337631674113575) c1143trrl c1143trrr
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8041555888742) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1992864827918) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x215212548615192546548540095000090000c0000), (unpackWindows 17 3 6 0xc4de29378001d00059331340a4ce29301d4001d001638c4cc29331d40a1d029638a0001c0000), c1143t⟩
theorem c1143tlll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlll.values = true := by
  decide +kernel
theorem c1143tllr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tllr.values = true := by
  decide +kernel
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 249120997843320) c1143tlll c1143tllr (by decide +kernel) c1143tlll_closed c1143tllr_closed
theorem c1143tlrl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlrl.values = true := by
  decide +kernel
theorem c1143tlrr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlrr.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 390921569457229) c1143tlrl c1143tlrr (by decide +kernel) c1143tlrl_closed c1143tlrr_closed
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30690140993) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trll.values = true := by
  decide +kernel
theorem c1143trlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trlr.values = true := by
  decide +kernel
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 216381077869394) c1143trll c1143trlr (by decide +kernel) c1143trll_closed c1143trlr_closed
theorem c1143trrl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trrl.values = true := by
  decide +kernel
theorem c1143trrr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trrr.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 337631674113575) c1143trrl c1143trrr (by decide +kernel) c1143trrl_closed c1143trrr_closed
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8041555888742) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1992864827918) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 4939975217
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff1cffc4fff1f3fc70ff133fc43ff1c03c7c3f0003c703f0000c003f030fc00ff1
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc8fff2f3fcb0ff233fc83ff2f0fcb03f230fcb0032c03f4003200fc80ff2
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcec3f38cfcef0f3b03ce30f380fcef033b00ce30338c00e0003b000e0033803ce
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf0ff3cf3cffcf3f3fcf0cf3c30cfcc33fffcecff38ffce0c0cf33cf
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 3919047217
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2c0380030fcb3f200c00f1c3c4ff2
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 3983047217
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf203c70f100c0031c0c7032
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfc038003cfc8ff2ffc8c03
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 4239047217
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c4cf100c303003c7cf1
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf3f3bfcec0383cecf38003
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 4559063217
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33303cff2ffc83f203cb0f2cfcb00e
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 4559071217
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf00ccccf0038ff2ffcb00e0fc80cdc3340f100c0c30c3c73f2
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 4559079217
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccfc038033cfc8ff2ffc8c33
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 4559119217
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03c70f10337cf03fc3c3000c0c3033c3ff0
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80f2c3c83f2ff340320f373cd3f37032
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1151tll c1151tlr
noncomputable def c1151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff3330cc333cccc3cecf380ce003b00ec338033
noncomputable def c1151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0f303c30fcc3c0cf
noncomputable def c1151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1151trl c1151trr
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151trl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trl.values = true := by
  decide +kernel
theorem c1151trr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trr.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1151trl c1151trr (by decide +kernel) c1151trl_closed c1151trr_closed
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 4559143217
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33c03f00e3338ff20fcb3f2ffcbcce
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 4559151217
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f033333cc0effcb00e00cf3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 4559159217
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfc038033cfc8ff2ffc8c33
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 4559175217
noncomputable def c1155tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x203bcf2c54e50003ba5000e3bcf2c60c50003ba50000000ca04ec50003ba5ab14000ee9595600779a8641801de6a015600779a801d801de6a0000000018062920000601ca48000180041801de6a18a700779a8
noncomputable def c1155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1065e79aaa000179e60780765e79aaa01d8000143aac50ef3cb900000194e098a7000050e3b143bcf2e60ca8ef3cb1ab2a3bcf2c400a8ef3cb183203bcf2c6ac80ef3cb13b2a3bcf2c60c50ef3cb9
noncomputable def c1155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015775444145) c1155tll c1155tlr
noncomputable def c1155trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1065e79856000179e61580765e79856055801dd538106007754e641801dd539956007754e055979e6b081065e79ac2641979e6b080005e79ac2055979e6aa99565e79aaa01d979e6b099565e79ac2
noncomputable def c1155trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aca8ef36673b2a3bcd99e0ca8ef3667ab203bcd99cec80ef366783203bcd99c00a8ef3667ab14000dd7c00380036178314000dd7cec50000483055979e61599565e798565394000120c0080ef3667
noncomputable def c1155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719696595030) c1155trl c1155trr
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719696595626) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bcc0018000), (unpackWindows 20 3 5 0xab2b0654eca8015ab210640ec80010629ccab0156320c041803b14e5558a831476280038000), c1155t⟩
theorem c1155tll_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tll.values = true := by
  decide +kernel
theorem c1155tlr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tlr.values = true := by
  decide +kernel
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015775444145) c1155tll c1155tlr (by decide +kernel) c1155tll_closed c1155tlr_closed
theorem c1155trl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trl.values = true := by
  decide +kernel
theorem c1155trr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trr.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719696595030) c1155trl c1155trr (by decide +kernel) c1155trl_closed c1155trr_closed
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719696595626) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 4559183217
noncomputable def c1156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f100c0c30f0c03f1
noncomputable def c1156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2fff40320fcb3fd33f7cfd0ff4ffd
noncomputable def c1156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1156tll c1156tlr
noncomputable def c1156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3ce3f3bfce033b0ceffc800ec0383ce
noncomputable def c1156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccf003c0cfc33fccf
noncomputable def c1156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1156trl c1156trr
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156tll_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tll.values = true := by
  decide +kernel
theorem c1156tlr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tlr.values = true := by
  decide +kernel
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1156tll c1156tlr (by decide +kernel) c1156tll_closed c1156tlr_closed
theorem c1156trl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156trl.values = true := by
  decide +kernel
theorem c1156trr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156trr.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1156trl c1156trr (by decide +kernel) c1156trl_closed c1156trr_closed
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 4559191217
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc038ff2ffc80330fc80fdc3f40f100c0c30c3c73f2
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 4623047217
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff203c70f100c0c31f0c4032
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccff338033033b0ce3338c33
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 4879047237
noncomputable def c1159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3300f1c3c400c00c00f0c3c00cc
noncomputable def c1159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c1159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1159tll c1159tlr
noncomputable def c1159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffce00cf3ce033b0ce0f38fce
noncomputable def c1159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1159trl c1159trr
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1159t⟩
theorem c1159tll_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tll.values = true := by
  decide +kernel
theorem c1159tlr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tlr.values = true := by
  decide +kernel
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1159tll c1159tlr (by decide +kernel) c1159tll_closed c1159tlr_closed
theorem c1159trl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159trl.values = true := by
  decide +kernel
theorem c1159trr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159trr.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1159trl c1159trr (by decide +kernel) c1159trl_closed c1159trr_closed
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 4879047277
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40cc00c00f0c3c30cc
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffce00cf3ce033b0ce0f38fce
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 4879047297
noncomputable def c1161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40cc00c00f0c3c30cc
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1161tll c1161tlr
noncomputable def c1161trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffce00cf3ce033b0ce0f38fce
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1161t⟩
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tll.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161trl.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
