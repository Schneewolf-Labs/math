import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1149M : Machine 4 := unpackMachine4 2376237217
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b0a000ec74baa8003b1dd758000143400065c92816758000143400065d971501580000a04ba800039d8aea0000e76355380001800000000060185380001802b20000e7600000003281
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5d0159775d5740565dd755d65d9755d57401cfb0405d65d975501580565dd755d65d9ab9015801cfb0755d0159ab9d5740002aa405d0159ab901759766ae405d0073ec1
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3000705760029) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbaabb2ed66aeaaecbb598baaab2ed662eaa002b59abaa800ad66aeaaacbb598ace800364e2eba000d938002ab2ed26aeaa0000e08002800060e000aecbb49abae800364e
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbaabb2ecebaeaaecbb3aebaaab2eceb000aacbb3acbaaab2eceb000aecbb3ac002ab2ecb3017401da15cbae800acb3015801da05cace800acb3aeba002b2cf55d0076857
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62055555) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197640acbb2e565c00280018000), (unpackWindows 11 3 5 0x15d74bae959dd57402eabaa9755015856140028000), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3000705760029) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62055555) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 2568237217
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc32303830f03c70f100c3c30c0c4ccd
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 3848237237
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1303303100c3030f0c00f1
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0e30c80f2c3cbc0e
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 3848237257
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f30c80f230380f1c3c4c0c00c3c30c0c4ccd
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 3848237337
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f1303c7c0f1003c4c031f00c700f1c0030f03000030c030000c30030f00c0300c
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30fc0c3cc30ffc03b300e3c038030fc03cb3032003c830cd3c3c7f0f1cc334300e
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 3848237377
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f303830f0038c3203cb00ec3c703103c4c0c00c3c3000c4ccd
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 3848237437
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f30c80f230380f1c3c4c3c00c3c30c0c4ccd
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 3848237457
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f1333703100c3c3030f3c31
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0ef0c80f2c3c830f
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 3848237477
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f1333703100c3c3030f00f1
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0ef0c80f2c3c830f
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 3848237597
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f30f033cc0e03c800e0c3cccd03c70f100c4030f0c0c3cc0c4c32
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 5256237217
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f030c30f000cc32303b00300340f1c3c403100c3c30c0c4ccd
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 5320237217
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc0e30c800e030c0f1c3c403100c3c30c0c4ccd
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 5512237217
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf13f3c40cf1303c7c0f10f3c7c330300c40330000c0f03030cc000f1
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30ff0c3f00c3fcc3800c300c3f300e0cc3b30320c33730cd0c038f30e
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 5896237217
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c0d3337ccd30c40f100c3c30c0c70f1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cc00f303803303cf00f
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 5960237217
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cc3230380f303c70f100c3c30c0c4ccd
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 6216237217
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd4f400026a405d01599b92ea6000ec7400065d97152b0a000ec767a98003b1d67740001434000000328100019724a07533800018000000000601853800018001580000a075dd000050d
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27a98000382000a000183b53d015977501580565dd405d01597752b0a0000e0b53d0075ec101759765d340560075ec1017597666e753d65d99b9017401d7b0753d65d974d
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3658508245433) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x560076817000aacbb2ce7a9bb2ed669ea6acbb598ba9bb2ed660000ecb920cba9800ad669ea6002b598bae8003d56000aecbb498ace8003d569eba000f558ba9ab2ed66
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba9bb2eceb9ea6ecbb3ae7a9ab2eceb000aacbb3acba9ab2eceb000aecbb3acace800aceb2eba002b3acba80003adbd4f401da13cac80003adb9ea0000eb6e7ae800aceb
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24964982863) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716369190) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197640acbb2e565c00280018000), (unpackWindows 11 3 5 0x13d74bae959dd4f402ea7a99753015856140028000), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3658508245433) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24964982863) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716369190) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 7944237217
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d2935907cc4000040c6dd2101d2835907cc4000059064e15005280000140400000000c50114a1400035874a7e10d34d35829f8400034d60a7e10034d35800075359064a00000000003002851c00000c0000050d64192800021640c6d40a7e14d34d358
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d2934d641fc02144d640c6701d2834d641fc00085906543b00001064e200c014a00359017008503590319dd29f4d35a14274a7c00d68509d29f0d35a14214a1400001c09d29f0034d68574a7c34d35a15d29f4d34d6850001400002838001d59030a6e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1493585525) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x5906534d60d35800d64d34c34d30034d35900d641640c0000c0000), (unpackWindows 8 3 6 0x74a7c001d01d28014a000205285000140000), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1493585525) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 8200237217
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a000e07405500002810000000ca0400041d3615000ecac2a80003c2b0aa0000000006014538000180000ee9b2a800028e0e9a8
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500707170000e9b100c00032b040300010ac100c000560838200015856074aa2800038200013620e08002800050e
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81352733) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0acd9583a70ac195800701c1ce9b00018000), (unpackWindows 4 3 5 0x15455140028000), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81352733) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 8264237217
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe9b100c05500707170000c42100c002800050e0000842100c0004d884032a8a000e07400000032810001074d8540028e0e9a800000000601453800018001540000a04aa28000382
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41d300e03839d364d88621084200018000), (unpackWindows 4 3 5 0x15455140028000), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 8392237217
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12755854004bab18d801540000a040000003281001327562c0004c6318d8000000006014538000180000a393aaa0004d6318d8
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500727170000eab120c0004636483000158d920caa28000382000118c6c940005631b250000eac6c94002800050e
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815543581) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x93aa01c9d58d6318c6239380018000), (unpackWindows 4 3 5 0x15455140028000), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815543581) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 8904237217
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe9b120c05500707170000c4a520c002800050e000094a520c0004d894832a8a000e07400000032810001074d8540028e0e9a800000000601453800018001540000a04aa28000382
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41d300e03839d364d89625294a40018000), (unpackWindows 4 3 5 0x15455140028000), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 9096237217
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17718c634005d8e318d044f638c634019d8e318d0017601c634113d80718d00000000060145380001802df6000e34019d80718d0
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16e01c69b4000468eca1000a3a3aea4004468e9b100011a38a04000468e615067718c634005500002810000000ca04aa28003a1d
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1184813488336) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22638d36e8002800050e016e01d36e80028e34dba022718c69b400cc631a6d022638c69b400c8e31a6d000b18c69b4aa28000382
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4634767000118d1c5c004463474f000a38d1d7c00051cc403000b18d36e8089c634dba003318d36e80550074717
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370339770) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685972077) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46341c6801d23188e3100e31a380018000), (unpackWindows 8 3 5 0x3202dc08980aa001055140028000), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1184813488336) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370339770) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685972077) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 9352237217
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15547332840028e8eba900011a3985400000032810000c40ca04aa28003a1d2dfb1a6e341599ee34db82dfa000e3400003988180000000006014538000180566638d36e00550000281
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb8d1d7c0555374767015401d1c5c05bd374eba0001473100c0028e3475f2ab31a3a6c8002800050e000ae62143805bd371a752ab31a6e93405b8071a752a8a0000e0805b8074eba
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787016617) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d374dd371a0e3400e94dc4038c68ea398e6200018000), (unpackWindows 6 3 5 0xaac80b7015455140028000), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787016617) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 9416237217
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa393aaa4000464e6152a8a000e474000398828101540000a04000000328100011938a0405cba318c80173274632005c8e318c82d72000e3200000000180514e000060005bc64e8b0017201c632005cc6318c8
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa38c9d5c0003a32717000118c9c5c00049cc403000ae8cb2e8002c632cba015401c9c5c05a8072cba000a0001438002c9ccba2000b18c659405a8071965000a38c6594002ba319652a8a0000e080028e32cba
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748493149) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4632746438c80394631746238c64e880718c9d27300018000), (unpackWindows 5 3 5 0xb5015455140028000), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748493149) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 9480237217
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe65e4740005e5791d0000000ca04000464e6152a8a000e474003caf2ba02d72000e320003c9ccba0000000006014538000180000ecbcae800550000281
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550072717000a38c9d5c00049cc4030000cbc900c0004af240300017920e08002800050e016a01c6594aa280003820000e620e0805a8072cba
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686090921) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1795dccbcaf265e438c803900718c9d27300018000), (unpackWindows 5 3 5 0xb5015455140028000), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686090921) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 9544237217
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a807195d00011939854aa2800391d000a393aaa405500002810000000060145380001802d6e000e3200000003281
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa38c9d5c00049cc403015401c9c5c0003108403000a000143805a8072bba0000842100c0003988403
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x719007200e3193a4e63988621084200018000), (unpackWindows 5 3 5 0xb5015455140028000), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 9672237217
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a8a000e47400049d1b2501540000a04000000328100011939854004c9d18d80012e8c6360004c64e8b00000000060145380001802d72000e320004c6318d8
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550072717000a38c9d5c00049cc4830000e8d920c00046364832a8a0000e08002800050e000118c6c940028e4eaa9016a01c659405a8072cba
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61020965) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe3200e518c5d18c9d100e319380018000), (unpackWindows 5 3 5 0xb5015455140028000), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61020965) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 9736237217
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28e8eba900131a3a6c4aa28003a1d0000000ca04000468e61500011a3b09533d8e318d04cf718c6340b7d80038d00000000060145380001804cf601c63400550000281
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4c63474f000a38d1d7c00051d8483026718d36e800051cc483015401d1c5c002800050e016e01d36e8099c631a6d016e01c69b40998e31a6d2a8a0000e080998e34dba
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1281944033) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46341c6801d23188e3100e31a380018000), (unpackWindows 7 3 5 0x2dc09980aa001255140028000), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1281944033) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 9800237217
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ec6318d02dfa000e34005e80718d0017a38c6340099c634db8000000006014538000180026638d36e0099ee34db8
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e8eba90001ba60a04000468e6152a8a000e8740000003281017b4dc634005ec69b8d001540000a04000468e281
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25482696912) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b8074eba2a8a0000e08002800050e00131a3a6c8002ee31a75016e01c69d40028e31a75000b18c69d4002d371a75
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e3475f000118d1c5c0006e3471700014dd309c00051cc483000b18d3ae8002ee34eba000b4dd3b880550074717
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685985466) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1281997389) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x234dd374dc6918d071a0074a6e3b8c63188e3100e31a380018000), (unpackWindows 6 3 5 0x5b80aa001255140028000), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25482696912) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685985466) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1281997389) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 9864237217
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1c69c140400004d640e150000000031404015f31a71368005280000140400004d6405010057dc4d34d60015f0d34d3580057d34d34d60565f0000d3580000000000c00a147000003000057c00d34d60015f69c4d358
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a1400001c08000500000a0e00015c4d359f400050d34d67d0001534d359f4000569c4d67d00024c69c6954956171331a5525585a70c695495610d331a5500014359064a4956100331a552558534cc695401590034d67d
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90731184182813) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x955c4d6850d58550000cc4f0095434d6850c000069c69c2700025359054ec02554d35a1430000134d6405c0000590389030052800d6405c000571359f420001434d67d0800054d359f4200015a71a7dc8000071359017
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x955331a721c025570c69c870001434d6419c95617134d55b25585a713556c02550cc69c872558434d3556d585531a70c4f2558400d3556d58557134cc4f5615434d3313d58554d34cc4f56155a713313c95614d34d55b
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 378597075635279) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1481767231298) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 6 0x31a71a71a70c69331a0cc69c4d64d35834d600359a7137134d34d30d34c00d34d641a70c7133134cc0d33000cc0000c0000), (unpackWindows 8 3 6 0x25584015900954014a000245285000140000), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90731184182813) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 378597075635279) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1481767231298) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 10056237217
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc4f718c634313d8e318d02df638c634313d80718d00000000060145380001802df6000e340b7d80718d0
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb1a3af840028e8eba901711a3a6c4000468e61501540000a0400000032810000e624a04aa28003a1d
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789676497104) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16e01d36e8002800050e000b473309805bc631a6d2e2638c69b405b8e31a6d2e2718c69b4aa28000382
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb18d1d7c05c463474f000a38d1d7c00051cc483016e38d36e8b89c634dba016f18d36e80550074717
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 792839015866) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562309741) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231a0e3400e918c471880718d1d47300018000), (unpackWindows 7 3 5 0x2e005b9713015455140028000), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789676497104) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 792839015866) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562309741) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 10184237217
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a807195d00011939854aa2800391d000a393aaa405500002810000000060145380001802d6e000e3200000003281
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa38c9d5c00049cc483015401c9c5c0003129483000a000143805a8072bba000094a520c0003989483
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x719007200e3193a4e63989625294a40018000), (unpackWindows 5 3 5 0xb5015455140028000), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 10376237217
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3340ccd033c4ccf10c334c031003c43330000c0f0303ccc0c0f1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0cc3b330e00c0f3c320c0380c32cf33730320f0cb300e
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 10504237217
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33343ccd0033430cdcc334f330300c4f030000c030300ccc000f1
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0030c0cc30003f3c320c0380c32000cb30320f0c80303
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 10696237217
noncomputable def c1183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff303c3c0f330000c0f0300ccc03f30
noncomputable def c1183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33730cd0333400f13ffc0c031030c430cd
noncomputable def c1183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1183tll c1183tlr
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3cc30f03c3c03030fcc8300e00c3f3c32030c83c32cff3433cdccf343fcdcc0c83332
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1183t⟩
theorem c1183tll_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tll.values = true := by
  decide +kernel
theorem c1183tlr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tlr.values = true := by
  decide +kernel
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1183tll c1183tlr (by decide +kernel) c1183tll_closed c1183tlr_closed
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 10760237217
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd003c430cdcc334f330000c0f0300ccc0c031
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0c038030300c3c3c32cf3373032030cb3c32
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 10824237217
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dd37450000000ca04aa2800371d0001374dc74003ba6e9b0000000006014538000180016201ba6c00550000281
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a6e6170001372100c0003a6e403015401b985c000210840300013730e08002800050e000a37322a80003908403
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4dd31ba6e9b80374dc8721084200018000), (unpackWindows 4 3 5 0x15455140028000), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 10952237217
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd0333400f10ffc0c0310c33430f00f3c03330000c0f0303ccc033f0
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0c038033303ccc0c320f0c80fcdcf33403cdcc0cb3c32
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 11336237217
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3340ccd033c4ccf10c334c031003c43330000c0f0303ccc0c0f1
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0cc3b330e00ccf3c320c0380c32cf33730320f0cb300e
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 11464237217
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccdcf33430cdcc3340ccd3ccc0c031000c0f0300ccc000f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c03f303fcc030f0c0380333030c83c32cf0c80cf3
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 11592237217
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd3f3c7fcf10f3c7c0f1033c73cf1003c7c330300c40330000c0f03030cc0c0f1
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c3fc30fff00f3c033f00c030f0300cf30efcc3b300ecc0c8300e0cc383c03
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 11976237217
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaea465740028e5995d00012751854000518828100012720a04aa2800391d01540000a0405bd232cb8016f2ccb2e005bc9d48b0000000006014538000180016e01cb2e00000003281
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12cc9c5c0028e4ea2b015401c9c5c000464e4030001993900c0005232717000b993ae880028e4eba2000b193ae88002800050e000b9966574aa28000382000aea32e880003a8c403
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744855901) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x332cc6591cb32752599523200e4ea47327464e1c9cea300018000), (unpackWindows 4 3 5 0x15455140028000), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744855901) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 12040237217
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x667718c632199d80718c8667638c6320003caf2ba0000000006014538000180000eebcae8199d80038c8
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19193b3440005e5791d0018393b344aa2800391d000f193af4005500002810000000ca0400049d791d
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954526672) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33201cb6e8002800050e000127518580005e48382033238c65b40ccc63196d2a8a0000e0800049d4382
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1918c9d9c000464ea33001838c9d9c0550072717033318cb6e80003af240300012bc900c0028e4ea2b
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54909939130) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54895516013) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f2bc9d795e4ebca3190e3200e518c471880718c9c39380018000), (unpackWindows 6 3 5 0xcc800c015455140028000), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954526672) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54909939130) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54895516013) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 12360237217
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9cbe177c00272f7bdf0009cddef7c002730bbdf0009c806f7c00000000060145380001802cf2000df0009c8def7c0
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ddef865016601be1940048def8650012f7be19400000032810272f7c2f4009cddf0bd001540000a04aa2800381d
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42024766416) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c2f0cd2001237c3348004bdf0cd2001377c33480598070cb20012f85e194aa28000382000a0001438004be14cb2
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28df0a4f000177c289c00042f0a27000a38326ac0003e146170000f85120c0005e14483015401c185c0003df0a27
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69780611) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1278146661) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f0bbe1485e177c1ef80df000e10bbeef7bdef1bde01bc0018000), (unpackWindows 6 3 5 0x5980aa001255140028000), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42024766416) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69780611) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1278146661) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 14152237217
noncomputable def c1193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c3030f0c0cf0
noncomputable def c1193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334ff1ffc700df3c43f103c70f133c73f1
noncomputable def c1193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1193tll c1193tlr
noncomputable def c1193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce3f38c0ef038cce3f37fcdf3343cdcf34c32
noncomputable def c1193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fcc0cf03300fc030c0ff03
noncomputable def c1193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1193trl c1193trr
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1193t⟩
theorem c1193tll_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tll.values = true := by
  decide +kernel
theorem c1193tlr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tlr.values = true := by
  decide +kernel
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1193tll c1193tlr (by decide +kernel) c1193tll_closed c1193tlr_closed
theorem c1193trl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193trl.values = true := by
  decide +kernel
theorem c1193trr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193trr.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1193trl c1193trr (by decide +kernel) c1193trl_closed c1193trr_closed
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 14216237217
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd0fc73f1c03703103c4cf000c3c303fc30f1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc303cc0cf033338fcecf34c323038c03
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 14536237217
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f8a46320007c6318c8001f48c6320aa780038c8000000006014538000180016f1c522c00078e318c8
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11c51854000518828100011c20a040550000281016e38c638005bc6318e0016f48c63800000003281
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562309344) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438002e29195d2a8a0000e080028e3195d015401c70f40004631c3d000148c70f4002c63195d
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa38e28ac0004632797000148c9e5c0004638403000a38e2e88002c638ba200018a3100c0550072797
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774425506) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815543581) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118e071c4714c52348c63188e3100e38a300018000), (unpackWindows 4 3 5 0x15455140028000), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562309344) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774425506) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815543581) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 14856237217
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc3031f0c7cf000c3c3033c0ff0
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337ff133c7cf13fc700d
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f03bcceff3bc323f37fcd30c8c0e
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfff330ccf3333ccc33f
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
