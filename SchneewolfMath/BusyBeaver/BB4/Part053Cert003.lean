import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c283M : Machine 4 := unpackMachine4 25024717247
noncomputable def c283tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03fc00ccc00f300fc0033c000000330003c000fc00
noncomputable def c283tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc0ccf00f3c0fcf00f0c03fc03ff00cc303f0c0
noncomputable def c283tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212736) c283tllll c283tlllr
noncomputable def c283tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0c0f0333c0c3f030f00cfff00300ccc033f00c
noncomputable def c283tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcc3cf33f3cc0ff3033cccc330f0ccfc33333cc
noncomputable def c283tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c283tllrl c283tllrr
noncomputable def c283tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65472) c283tlll c283tllr
noncomputable def c283tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc4c331f0cc4cf31f00c4cc31fff300031300c7cc31
noncomputable def c283tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0d33037cc0d0f034f00df0034300dcc037f00d
noncomputable def c283tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c283tlrll c283tlrlr
noncomputable def c283tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0d3cc37f30d33c34330dff034c30df0c37330d
noncomputable def c283tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcd30f37c3cd33f34c0cdcfc34ff0dffc37c0cd
noncomputable def c283tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c283tlrrl c283tlrrr
noncomputable def c283tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c283tlrl c283tlrr
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c283tll c283tlr
noncomputable def c283trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf33c2cff08c033ccc0b3f02cc0083c02cf00b30c2
noncomputable def c283trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333f0cffc3330ccc3c333c0cff033330cf3c33
noncomputable def c283trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c283trlll c283trllr
noncomputable def c283trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f33fccfff33003cc3f333cccff33333ccf3f33
noncomputable def c283trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfcc03f3cc3ccf0f3fc3ccc3f3
noncomputable def c283trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c283trlrl c283trlrr
noncomputable def c283trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c283trll c283trlr
noncomputable def c283trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fcc03ff00fc303f3ffcffff333fcc3ff3cffcc003f
noncomputable def c283trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0fcfc3fff0ffcc3ffc0fc0c3f330fc3c3f
noncomputable def c283trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c283trrll c283trrlr
noncomputable def c283trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00ffcc3fff0ffcf0fff03fc30ffcc3fff0ff
noncomputable def c283trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffccfff3cffff3ff03fffcfff
noncomputable def c283trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209919) c283trrrl c283trrrr
noncomputable def c283trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c283trrl c283trrr
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c283t⟩
theorem c283tllll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tllll.values = true := by
  decide +kernel
theorem c283tlllr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlllr.values = true := by
  decide +kernel
theorem c283tlll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212736) c283tllll c283tlllr (by decide +kernel) c283tllll_closed c283tlllr_closed
theorem c283tllrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tllrl.values = true := by
  decide +kernel
theorem c283tllrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tllrr.values = true := by
  decide +kernel
theorem c283tllr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c283tllrl c283tllrr (by decide +kernel) c283tllrl_closed c283tllrr_closed
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65472) c283tlll c283tllr (by decide +kernel) c283tlll_closed c283tllr_closed
theorem c283tlrll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrll.values = true := by
  decide +kernel
theorem c283tlrlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrlr.values = true := by
  decide +kernel
theorem c283tlrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c283tlrll c283tlrlr (by decide +kernel) c283tlrll_closed c283tlrlr_closed
theorem c283tlrrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrrl.values = true := by
  decide +kernel
theorem c283tlrrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrrr.values = true := by
  decide +kernel
theorem c283tlrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c283tlrrl c283tlrrr (by decide +kernel) c283tlrrl_closed c283tlrrr_closed
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c283tlrl c283tlrr (by decide +kernel) c283tlrl_closed c283tlrr_closed
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trlll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trlll.values = true := by
  decide +kernel
theorem c283trllr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trllr.values = true := by
  decide +kernel
theorem c283trll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c283trlll c283trllr (by decide +kernel) c283trlll_closed c283trllr_closed
theorem c283trlrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trlrl.values = true := by
  decide +kernel
theorem c283trlrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trlrr.values = true := by
  decide +kernel
theorem c283trlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c283trlrl c283trlrr (by decide +kernel) c283trlrl_closed c283trlrr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c283trll c283trlr (by decide +kernel) c283trll_closed c283trlr_closed
theorem c283trrll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrll.values = true := by
  decide +kernel
theorem c283trrlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrlr.values = true := by
  decide +kernel
theorem c283trrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c283trrll c283trrlr (by decide +kernel) c283trrll_closed c283trrlr_closed
theorem c283trrrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrrl.values = true := by
  decide +kernel
theorem c283trrrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrrr.values = true := by
  decide +kernel
theorem c283trrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209919) c283trrrl c283trrrr (by decide +kernel) c283trrrl_closed c283trrrr_closed
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c283trrl c283trrr (by decide +kernel) c283trrl_closed c283trrr_closed
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 25024717267
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f2e00225839468108448e51a842112005b8002960000e2963910003ca58e4400000000400aa38000100e51a00010239468008448
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfca0108c3500000008a040550002c1d3f2800230d40038a58e6c3f2e8422580077811296001de844a580003ca58e6c
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1085419850080) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4b1138301f8014a98807e2252a6201540000e0c07e2112c5d000e894b0f40028052c5d01f8044b174002800050a
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a2587f33f288449b2c07e0118bd301f88462f4cfca00026cb0000296225c0004a58d9f000a0162eacfca01126cb
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78754691) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1085050752053) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1296052c2252422404480292108021000200010000), (unpackWindows 6 3 5 0x7e1f940154001c0028000), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1085419850080) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78754691) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1085050752053) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 25024717447
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f38dde4dcea000a160003d9edde4000efe377900038a16dbc00000000400a8380001009a16000040005a8002858
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ee60142d5407df39ce35000a0142d5407dd9fce350150000ac777340002b2d01f70b3f8d407dbf9ce35
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59edc9f0001c6e4e0f734000058b00002859e5c00042cf383000a0001028fb9800244201500000e0c0003db9383
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfce71bbc003d9fc6ef000efe71bbc07d8a167cf0001ce3727c0028056aa33ee6015aa8c003c2cf6ef
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66641055) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33688979929) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ce71fce59fc142c0142167f38d7f1b67b40010000), (unpackWindows 7 3 5 0x3ecfb9ee680150001c0028000), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66641055) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33688979929) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1984773207
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03100cc73cc0c33003cc0000c430c0cc3033000000030000c03000cc0
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003cc30f0f30b3cc2300cf30020c308c33d300f4033d0c00b30c2
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 3271173207
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82e00001624000000228100014788a04b763f0fe486496fc3f1000563f0fe48bdd8fc3f921925ee8fc40000a016e8c1705ee8fc400001ba3c400000000010059920000400ac480001005c16016e861705bf0fc40
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5be1fcbb1bb2587e1eb4002e1fcbb192e187e1eb6ec951f87ad82e187e1eb4ac961f87ad92e147e1eb64b80b747ad82e147e1eb40560002da500002dd1e560b30002da582e02dd1eb4ac951f87ad
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523293287817) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19258b7483e000bba3d8297058b7483e5c160000c0a4b83f0f5e1bb24fc3d784002800060abb25ba3d7860b86e8f5e192e1ba3d7864b8005b5d1bdef87f2ec60b8005b5d12b24016d7460b83f0f5e1
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7661f893fbdd947e24fcb7661f893f01582dd24fe0b300004830158000120cb7651f893f2deefc3d9c9925800286e016efc3d9c9925e1f883e649747e20f9705e1f883e5c16000a1baf7bbf0f672
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582110312510) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789168769969) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb787e28fc0b747e1fba3c0010000), (unpackWindows 15 3 5 0x17bdcb7b80b7bb24564a4b84170bdd85bb0056324b5c1705980028000), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523293287817) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582110312510) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789168769969) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 3274373207
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33766e8fe485e59ba3f920b766e8fe4892e0016e8c00566e8fe48bdd9ba3f9200006e8f1006496016e860ac4800010000000000401664800010083120000400002805ba30
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16f47f2ec4b7bd1fcbb1bb242dd1eb72c90b747ad000b47f2ec40560002da55c18000b6940000b7479500014788a072c9000058992cc000b694ac90b747ad
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92f2016d949925800286e000a000182a4b8000060a000bba3d828ac9005b5d1bb24016d7464bcd1fcbb1cdef47f2ec579bd1fcbb164962dd33059258000302
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdd82dd24fd796000296f01582dd24fcb760b7493fbdd82dd24fe4b300004830158000120f37bee8f6722defba3d9caf7bee8f6725e6fba3d9c97060000483
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24677774962) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263053155249) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5b16e9ba3c0010000), (unpackWindows 20 3 5 0x92f2bcdf37bdef72dee02df2c95d922b2525c179666ecbdd85bb170600ac649725980028000), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24677774962) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263053155249) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 3277573207
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb87f2ea4aa90b787a5baa42de1e940000b7479500000008a0400051e22810154000b674b756f0fe485492016f1000556f0fe480001ba3c40000000001002a8e00004013068000100000a016e8a2f756f0fe48
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbdd42de24fc0550b7493f2dd42de24fc05500003832defbc3d5caf7bef0f57292600001a2d524800286e000a0001428002ee8f50a2aa4016d344b7be1fcba9bdef87f2ea64980002db5baa4016d38405bef0f572
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24664591273) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16c5bc0b74de1fba3c0010000), (unpackWindows 12 3 5 0xbdee5bdc05bdd522aa524c2f7516ea0154a9240028000), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24664591273) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 3287173207
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d559937502b55664dd402d542737502b5509cdd40015599375000028059928542e01664a2ea3800010000000000400aa380001000001993440005509cdd40
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5ab9baaa9000b26eaaa4002b9baaa9016ae6eaaa4b5ab9baaa985d4000b274aa8004e6a500012688a040000b326950154000b276aa8004e6a5
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54120009d9805a89cd56a000a000142950b800050a000b993542aaa800594c92aa02cc9b76aa80002bb92d6b26eaaa6b5ac9baaa92aa00165326aa80b326dd
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb550b32837ad542cca0dcb55004e837ad54013a0dc0550b32837ad6b99355a80550000383ad6a27355a805ae64d56a2d6b99355aa1750000383
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780217931114) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24370719401) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x164599004ecc9a27340010000), (unpackWindows 12 3 5 0x542f5ad4b5a80b5aaa0554217556aa2d5402a80028000), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780217931114) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24370719401) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 3290373207
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5d728261d520000000000850100528261d520055ca75435e485d729d50d792055ca098754802a06c0002610000050027542829224009d50a0928700000200000000000080052870000020000001d50d0800014a75435e48
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x55d750d797295d75d435e5ca4000550d797291575d87545ca575d761d517290055d435e5ca5729209d50d250001587545ca5224a00009d1d0000027543454014a00009d1d14a4827543494015761d51729
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1355842817) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x55c261d294855d709874a5215728240e8129729200240e2600528240e812975ca0903a04a00015d50d2828000500000a0a292240000282852a000261d6d5ca48009d25457292000089615ca80009875b4529200240e26
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x55ca002612775d728009849dc52a000241b3b15728275448dd75ca09d512375ca8000906cec014a000007034892800001c0c55d775434a7a29224000241d8015775434a7a5d75dd50d29e8014a09d51237
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411041414990418) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90787021277521) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x9874009d00260275400241d50d000080000), (unpackWindows 14 3 6 0x5ca8052a05d75c55d70055d729214a4975ca15729224a00528a489000140000), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1355842817) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411041414990418) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90787021277521) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 3293573207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5551baec975d4000b2755270002bc100002cd1a54000000228100014688a040550002c9d2aa59a374e00028059a2893ae01668a2ea3800010000000000400aa3800010000019a34403aa9668dd38
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15d50b34937eaa40141c9c0550b3493775d40000e0faaee68d56a01540000e0caa900507275492000a19a4eb800050a000b9a354295270b346dd2aa40165347aa900594d1000a0001428aaee68d56a
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500371463881) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5916699a340010000), (unpackWindows 11 3 5 0x1d574aaec9d7eaa455495272baa75d402a80028000), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500371463881) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 3319173207
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2dd80167922f760059e482dd9ba3f922f760a2fe480159ba3f922f766e8fe48015828bf921925805ba18000a016e8c0ac480001000000000040166480001000001ba3c400b760a2fe48
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdef17f2ec4002d1fcbb1016f17f2ec6ec90b747ad000b17f2ec4b7bc5fcbb1bb240145eb40560002da52b240145eb40000b7479500014788a06ec9000058992cc000b694ac90b747ad
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16e28bd9c8b7b8a2f672000bba3d8299258000302000a000182992580028ee2b24016d746f7b8b3cbb1bb24000b31405b8b3cbb12def47f2ec6f7bd1fcbb12dee2cf2ec6ec9005b5d1
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f760b7493fbdd8000a59c0560b7493f2dd801464fef76005193f2dd82dd24fef7b805967292cc000120ef7bee8f672016fba3d9c8b7bee8f6722dee01659c80560000483
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262977865330) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24647814065) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb601645ba0051dd1e28bc0010000), (unpackWindows 12 3 5 0xbdee5bdc05bdd922b257bb0b7600ac649725980028000), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262977865330) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24647814065) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 3322373207
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x21404000058f0850114c88009b81c0c64c7d63e05065931f58f814193220026e07000531f58f8140c50b0027d61800014009f58c05309000002000000000000800b1890000020000001f58f0800564c7d63e050
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3227000026d3453140027cb593196563e064c5931958f819311596563e064c5965958f819310056563e064c5931409f58f2d0001563e064c4014c00009f250000027d63c5542c600009f2514c5027d63cb4531958f81931
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 443189085342473) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6593024d18948c50b0000937e1593024d1894993140024d12e0053024d18948c64c0934625200015f58f3028c50b000006020001400003028c64c09b819890053026e06624564c09b819896593026e0662453140024d12e
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x193220024dc4731930000251bd964c09f5943f0053027d650fc564c09f5943f14c880093711d93190026cc8250b180000240d96597d63cc8215965f58f3208c6597d63cc8214c64009b3208014c00000903
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1483867409538) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 443189087947609) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x9f0026c27d60024df58f000080000), (unpackWindows 18 3 6 0x64c88532265964c65915965931914c64015964c50531465930c64c15930014c3142d42c6000140000), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 443189085342473) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1483867409538) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 443189087947609) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 3325573207
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x850185931d58f7940c84c7563de5015931d58f794213140026de4000531d58f7941964c7563de5014c50009b7900c50b0027561800014009d58c05309000002000000000000800b1890000020000001d58f080193140026de40
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1932158f799313216563de64c4532158f799316596563de64c4015958f799311596563de64c6165958f7993184c5027563cb4531409d58f2d64c5027563cb542c600009d2584c5000002c24000009d58f150053000027494000558f79931
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1492157697) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x196597563cc7a00565d58f31e856597563cc7a00015d58f3028c50b000006020001400003028c50b0000937614c50009d2d66164c09b7a1513213026de8544564c09b7a1513144000026d34014c09b7a1516593026de8545931400274b59
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x85930275650fcc84c0000946f15930275650fe13140024d02f00530275650fd964c09d5943f14c50009340bd42c600000903005300000240d93210026cc7a32165d58f31e853210026cc7a84c84009b31e993140024d02f
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 587523430796410) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 583983900891441) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x274009b09d59d58f000080000), (unpackWindows 20 3 6 0x84c85932114c84c85985965965915964015984c51931414c50c84c85931964c15930014c3142d42c6000140000), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1492157697) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 587523430796410) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 583983900891441) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 4544773207
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4310000a2740540a2e9b1000028b965400000022810000e588a04054000289d62180145c8000280517202a180145c81883800010000000000400a8380001000001172c4026860051720
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4310000991d134000264743100000e0e689805143a01500000e0c0540a2e62f2a2601450e8002c5cb40a2a1801450e9886000040a44d028ba6c4002800040a9a180001029889805143a
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152135653809) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x51145d172c0010000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152135653809) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 5824773267
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6dd00167522f740059d48015001675216d40059d482dd00167520000668f100000a0166882083800010000000000400a838000100449600004024b80059a20
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7b8b3aba16dee2ceae864b68b3aba1016e2ceae856db8b3aba10150000b2757040002c9d00000008a0400051e228100002cd1e540028b3aba1
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1178297444452) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16db805946a2dee01651a8002e68f40a92da016514805b805946a44962cd1b04002800040a2a24000b2b5a890002cadba24000b2b64b8000040a
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b740002967bdd0000a59ca8900595d35b50000a59cb7400029676a24000162ee89000058bbdee01651a805400003835c100000e0c0540b3493f
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888578016362) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262978960289) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5916699a3c0010000), (unpackWindows 19 3 5 0x17bddb7b96f75b6e02dee8935122a2525c24b6a24bbdd0dba0b742e085b5002a00028000), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1178297444452) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888578016362) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262978960289) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 5824773447
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a988a070fa8000589661fdd4e3519878002af400000008a05f55805dd18000a01774c0ac480001000000000040166480001000001dd4c401987f7578c4
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1582eeb13cacc005d7eb000bdd4d82aab300004830158000120f0f88bbabdd7d560000c0b0fa8bba9adaacc000ba940560002ea5c3e22eeaf34002800060a
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12298645) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5d1775dd4c0010000), (unpackWindows 8 3 5 0x2b3187d598780ac7d5755980028000), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12298645) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
