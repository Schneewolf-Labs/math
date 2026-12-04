import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1138M : Machine 4 := unpackMachine4 9666373247
noncomputable def c1138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc00c303f0c003303f30000003f000ff00000c0
noncomputable def c1138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f4003d300f400310033030cc0f3300331
noncomputable def c1138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261312) c1138tll c1138tlr
noncomputable def c1138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8c33d3ccf4fc3d030f4cc3d0f0f4033d
noncomputable def c1138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3cf00f3f03cfc330c3c83cf23c0ccf333
noncomputable def c1138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1138trl c1138trr
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1138t⟩
theorem c1138tll_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tll.values = true := by
  decide +kernel
theorem c1138tlr_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tlr.values = true := by
  decide +kernel
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261312) c1138tll c1138tlr (by decide +kernel) c1138tll_closed c1138tlr_closed
theorem c1138trl_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138trl.values = true := by
  decide +kernel
theorem c1138trr_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138trr.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1138trl c1138trr (by decide +kernel) c1138trl_closed c1138trr_closed
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 12226373247
noncomputable def c1139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c0fcc0000c00c3003c00000003000fc003fc00
noncomputable def c1139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d00cc4003d300f43ccc0f303fcc00c3300031
noncomputable def c1139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c1139tll c1139tlr
noncomputable def c1139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0c830f20f3c8f33d3f0f4033d30cf43032
noncomputable def c1139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3c3c0f3f03c300f3f0ccf3330003cf00f
noncomputable def c1139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1139trl c1139trr
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1139t⟩
theorem c1139tll_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tll.values = true := by
  decide +kernel
theorem c1139tlr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tlr.values = true := by
  decide +kernel
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c1139tll c1139tlr (by decide +kernel) c1139tll_closed c1139tlr_closed
theorem c1139trl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trl.values = true := by
  decide +kernel
theorem c1139trr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trr.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1139trl c1139trr (by decide +kernel) c1139trl_closed c1139trr_closed
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 14786373247
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc7fcc00c3303cccfc3000cc000003f0000c3003cc0
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfc3cf23c0ccf03f3ccf430323c0f4033d30cf430f2
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 17346373247
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3303cc03f303fcc03c303f0c000003f0000c3000cc0
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d000c40331300f4fcccfc3300ccc0f333fccc
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323ccf7f33d0c0cbc33dfc0f4033d30cf4333d
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f3c0fff03f3ccfcf033fc3c83cf2ff3cbf033
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 21186373247
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310c3303ccc000c40cc000003f0000c3003cc0
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33f0f3c8f0333c0fc30323c0f4033d30cf430f2
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 22466373247
noncomputable def c1143tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf300fc00c3300cc000003f0000c30003c0
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f4033d003f4c03d000c4033103cc4f03d
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c1143tll c1143tlr
noncomputable def c1143trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c830320c3c80ffd0f3f403fd0cff43ffd
noncomputable def c1143trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcfcff3cffcf33f0ffc8f0333c0fcf0ff
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1143t⟩
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tll.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlr.values = true := by
  decide +kernel
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trl.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trr.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 25026373247
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d03cf4c03d000c403313c0f433c00c33030c000003f0000330033cc
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fc03ff3ccfcff3f0c3fcf03303fcc30f2333f430320f3c8f03f
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 709573267
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03bc3330c8c3df0f400e00c4cccf3300cc0003c00c333031
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 712773267
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03bc3330c8c3df0f400e00c4cccf3300cc0003c00c333031
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 715973267
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf00e30ccc32f0f4032003b031f330031c330000f0000cc3330c3d
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 728773267
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33003b00e30c8c3df0f7c3230c7ccc00c40cc0003c003333c31
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 731973267
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c038c33f0c803230c800e30f7ccc00c40cc0003c003333c3d
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 744773267
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03ec0f8c3230f7c3df0cb031f330031c330000f0000cc3330c31
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 747973267
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0fbc3330c8c3df0f403e00c4cccf3300cc0003c00c333031
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 751173267
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0f8c3330c8c3df0f403e00c4cccf3300cc0003c00c333031
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 767173267
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130f4cccf330031f0300cc0003c0030330cc
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0f8c33c0c8c3200fbc33
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 3266373287
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f30c8c3df0f7c3300c4cccf3300cc0003c00c333031
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 4546373287
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fc33003cc32f0f403230cf031f330031c330000f0000cc3330c3d
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 10946373287
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff0cc00ff0c803230c8c3330f7ccc00c40cc0003c003333c3d
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 16066373287
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc3300fcc3230f7c3df0cb031f330031c330000f0000cc3330c31
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 17346373287
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f30c8c3df0f7c3300c4cccf3300cc0003c00c333031
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 706373327
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300ccf03030c3c33cc000303000003c00fc00c0c
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccc323ccbc33f0f4f3df33003130f7f3d
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 4546373347
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0c03030c00003c00fc00cc0
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4f31fcc4c3dc0c43313333ccc00c7331
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32c3c8cf2c0c8c32ccf4f3dfcf7332
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ccf3f0ccf33fccfcf3
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 17346373347
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4cccf330331fc33cc0f033f000003c0003000cc
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff33f3cbc33f3ccf32fcc8c323cf7f3df0c8cf2
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 712773367
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f100c7031c3c70cc3333c0c0003c000333ccc
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff0ecc38f0ef0ccc0ef038f320ccb332fcc830e
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 725573367
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7c3d3cf40313333ccc30f7f0c3033c0cf300000f003f0000300cc
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fccccf3f0cff0e30ccf330c38c0ef038f3230c83320038f0e
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 731973367
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x323cf7f3d30f7ccc00c7c3d0333c0cfc33f000003c00f300ccc
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff333c3bc0e0c3800e0cc8f32303bf0e
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 744773367
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f4031f0c4cf10330ccc0003c00f033ccc
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf3efcfbc3330fbc3e30cbc320cc833e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 751173367
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df33003130f40cc0003c00f030ccc
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33e0cc8c3ef0f8f3e
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 767173367
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33000310f030330c0c333f0c0ff303fc0000003f000fcc00300c
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0cf33c0ccfc333cccc003e030f830323f0f4f33d0f0c8033e
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 4546373387
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc333cc0f033f0c03030c00003c00fc00cc0
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf7f3130f7c3d0cc7331f330031c0c4f31
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cf0f233cbcf2ccc8f32fcf703230c80f2
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30f33cfcf3ccccf33fcccc0f
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 17346373387
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f40313333ccc0cc7f0cf303c0c0300000f003f0033000cc
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffccfcf3f0ffc3333cbcf23ccbf3d30cbc32fcc8333
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 706373427
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3300c4c3df0f40fc33f0c3c0003c00f0f3cfc
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 706373447
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3df0f4c3233f3cfc0003c0003f0031
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 709573467
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc0ef038c3230f7c3df0c8c31f3f003103f0000c003c0033f3c31
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 712773467
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc3330c8c3df0f4c0e00c4cfcf3f00fc0003c00c3f3031
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 715973467
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc0e30ccc32f0f7032303b031f3f0031c3f0000f0000fc33f0c3d
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 719173467
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5cd2000b67400000022810152000b675b4580029ec016e016f14173b805bc508d16000a7b1b45ef0f6cc000a016ee928b9805bba4bd16000040000000001002a4e000040269380001000001bc3e252345ef0f6cc
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11a005b5e39de8000162d6da005b5e35cd20000e0d73b8002a6e01520000e0cb7a000058b00222de28fa8b9800048aa2da2de28fa8b98b787dd9de8000b6b40028b787dd000a000122805b8002a6e
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788663381421) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb62de00010000), (unpackWindows 15 3 5 0xb9dc05bcef42de808d16da5173002345b6345b68b5cd202a40028000), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788663381421) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 725573467
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc0ef038c3230f7c3df0cbcfc03f0cfc30f0000f00003cf0f0031
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 731973467
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f038c33003803230c8c0e30f7cfc00c40fc0003c0033f3c3d
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 741573467
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 744773467
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc33f0cbc3d30c8c3ef0c7cfc00c40fc0003c0033f0c3d
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 747973467
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc32f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 751173467
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 757573467
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 3266373487
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30c8c3df0f7c3300c4cfcf3f00fc0003c00c3f3031
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 4546373487
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303cc32f0f703230cf031f3f0031c3f0000f0000fc33f0c3d
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 16066373487
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cbc3d30cbc33f0c7cfc00c40fc0003c0033f0c3d
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 17346373487
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc32f0f4c32f0cfcfc00c40fc0003c0033f0c3d
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 3266373527
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03d03cc7c03d00ff030fc033f0003103f0003c03cf00f0c000003f0003f300ffc0
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3f33cf3cf3c0cc33f20ffc8f0cff3ff7ccfdf0ff43f3d0ccf7cf3df03f43032
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 16066373527
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c43313ff3ffc00c4cfcf3f03c00003c0003f03fc
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff2f0cfc3f30cbc32f0f7cfdfff4cf2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 8386373547
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f430fc000c40f3103f00333c00003f00000f003f3c
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf3c33cfccf3cf3c3ff200ff430320cfc8f033
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 12226373547
noncomputable def c1190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf000fc000303f0c0ff303fc00fcc03f0000000030000f003ff00
noncomputable def c1190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3d00ff4f03d3f0f4f33d00cc40f310c3f03cfc000c4003d
noncomputable def c1190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262080) c1190tll c1190tlr
noncomputable def c1190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c300f3f0ccf3333fccc3ff2000cc3cf20f0c830f20cfc8f033
noncomputable def c1190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf0cc3cf30f0303c3c0f3f03c3f0f
noncomputable def c1190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1190trl c1190trr
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1190t⟩
theorem c1190tll_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tll.values = true := by
  decide +kernel
theorem c1190tlr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tlr.values = true := by
  decide +kernel
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262080) c1190tll c1190tlr (by decide +kernel) c1190tll_closed c1190tlr_closed
theorem c1190trl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trl.values = true := by
  decide +kernel
theorem c1190trr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trr.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1190trl c1190trr (by decide +kernel) c1190trl_closed c1190trr_closed
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 14786373547
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f31fcff03ffcffff030fcfc3f00fc000003f000fc0f033fc
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0ffc8f0333c3fcfffd0c0c8f3fd3c3f403fd03ff433f2
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 21186373547
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d0fff0003103cc430fc00003f00003f0033fc
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffc3ff203ff430320cfc8f033
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 25026373547
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd03ff4003103cc4f03d0c3f033fc00003f00003f003ffc
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff03fccf0ff0cfc83ff23c0cc33ff
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 725573567
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfc000c430fc0fcf3ff3cfc3f3f03c0ccf0030000003f00003c03f33c
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33cfccf03300f38f3ce3c3ccf0ce0333833323c0f430320fcc8fcce
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 741573567
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc303200ff8003100003f0000c3f0f03d
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 747973567
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8f03dfc0f430323c3f3f0fc00003f0000c3f00031
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0ccf3fefcff8f033fc3f803fefc0f830fe3c3f833fe
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 767173567
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cc0ff30c0c803fe03ff83ffc000c430fc00003f0000cff0f03d
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 3266373587
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf31f00f40cfc0f3f000313f30003c000003f0003c30030fc
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccf00f3cf03300fccf0cf033f43032f0cf4333d003f433f2
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 16066373587
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffcfff003133f3cfc0003c0003f03fc
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffffff4c3233f7cfd3ff7c33
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 709581227
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d3fc7ff10fc4031c0c73f10f300ccc33000c0003c00c0333cc
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f338c323338fce3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 709581247
noncomputable def c1201tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c73cc00c700c0003000f0030cc
noncomputable def c1201tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ff1ffc43f1f0c40f1c3c73f1
noncomputable def c1201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1201tll c1201tlr
noncomputable def c1201trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1201trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38cce30cbc32303bcce
noncomputable def c1201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1201trl c1201trr
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1201t⟩
theorem c1201tll_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tll.values = true := by
  decide +kernel
theorem c1201tlr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tlr.values = true := by
  decide +kernel
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1201tll c1201tlr (by decide +kernel) c1201tll_closed c1201tlr_closed
theorem c1201trl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201trl.values = true := by
  decide +kernel
theorem c1201trr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201trr.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1201trl c1201trr (by decide +kernel) c1201trl_closed c1201trr_closed
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 709581267
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf330cc0f3300c0003c0000300cc
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f4ff1c0c43f1cfc7ff1
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1202tll c1202tlr
noncomputable def c1202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbffd00cb3fd33f7cfd0ff4ffd
noncomputable def c1202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffce30cc3ce0338ccef338fce
noncomputable def c1202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1202trl c1202trr
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202trl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202trl.values = true := by
  decide +kernel
theorem c1202trr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202trr.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1202trl c1202trr (by decide +kernel) c1202trl_closed c1202trr_closed
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 709581327
noncomputable def c1203tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc003300fcc00cf0033003fc0000000c000fc000c300
noncomputable def c1203tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f030f00cfc0303c0cfff00000cfc303fcc0fcf00300c
noncomputable def c1203tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261888) c1203tlll c1203tllr
noncomputable def c1203tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf30ccccff330c3ccffc30c0cc3cc33f30c3fc33f0cc
noncomputable def c1203tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3d03fc4f03dfc0f43c31fff3000310c0c400f1
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1203tlrl c1203tlrr
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261132) c1203tll c1203tlr
noncomputable def c1203trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f4f0fdfc3f43cfd3fcf7ff3dff0f4f33dfccf430fd
noncomputable def c1203trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30320fff4fffdffff7f3fd00ff433fd3cff40ffd
noncomputable def c1203trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c1203trll c1203trlr
noncomputable def c1203trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc33ce0ff38f0333fcc8300e0f0c8fc323ccc83c0e
noncomputable def c1203trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3fc3cffcf3fcfccff33ff0ccf333fcccfff33
noncomputable def c1203trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c1203trrl c1203trrr
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1203t⟩
theorem c1203tlll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlll.values = true := by
  decide +kernel
theorem c1203tllr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tllr.values = true := by
  decide +kernel
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261888) c1203tlll c1203tllr (by decide +kernel) c1203tlll_closed c1203tllr_closed
theorem c1203tlrl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlrl.values = true := by
  decide +kernel
theorem c1203tlrr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlrr.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1203tlrl c1203tlrr (by decide +kernel) c1203tlrl_closed c1203tlrr_closed
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261132) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trll.values = true := by
  decide +kernel
theorem c1203trlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trlr.values = true := by
  decide +kernel
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c1203trll c1203trlr (by decide +kernel) c1203trll_closed c1203trlr_closed
theorem c1203trrl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trrl.values = true := by
  decide +kernel
theorem c1203trrr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trrr.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c1203trrl c1203trrr (by decide +kernel) c1203trrl_closed c1203trrr_closed
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 709581387
noncomputable def c1204tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f303f3003c303f0c03f003fc0000000f000fc000f300
noncomputable def c1204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d000c403f103fc4c0cc30030cc0c30c30cccc
noncomputable def c1204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261312) c1204tll c1204tlr
noncomputable def c1204trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80cfd0f3f403fd3ccf400fd0f0f4fc3d0ccf430fd
noncomputable def c1204trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3330f0ccfc330cccc30330c3383cce0cf38f033
noncomputable def c1204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1204trl c1204trr
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1204t⟩
theorem c1204tll_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tll.values = true := by
  decide +kernel
theorem c1204tlr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tlr.values = true := by
  decide +kernel
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261312) c1204tll c1204tlr (by decide +kernel) c1204tll_closed c1204tlr_closed
theorem c1204trl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204trl.values = true := by
  decide +kernel
theorem c1204trr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204trr.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1204trl c1204trr (by decide +kernel) c1204trl_closed c1204trr_closed
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 709581427
noncomputable def c1205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tll.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 709581447
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d3fc43f1cfc7ff1c0c73fc00c703c0003c00c3f0c31
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc323338fcefff73fd3ff7cfdc3f4cfd0ff4c32
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 709581467
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7ff130f73f1f0c43f13fc7031cff0031c0f0000c003c00c3f0c31
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f3bfce333bc32303bccefff73fd3ff7cfdc3f4cfd0ff4c32
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 709581547
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d3fc7ff1f3c7c3133c43f100c70fccff3c000003000c0f0c31
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fce30c8ffdfff7cfd03f4cfd0ff7c32
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 712781207
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdc0f4ff1ffc4c3d0fc4cf1f3c40310003c00c0c73f1
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfccef038cce3f38ffdfff43fd33f7cfdcff4c32
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 715981207
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdf0f40fd33f7ff1cfc4ff1c0c4000f0000310fc4c3d
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ff38c33cf3bcce0f38fcec33b00e0338c32fff40320038cce
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 3279181207
noncomputable def c1211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c1211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c1211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1211tll c1211tlr
noncomputable def c1211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0efff4c32303b3fd33f7cfd0ff4ffd
noncomputable def c1211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33f033f338fceff3bc33
noncomputable def c1211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1211trl c1211trr
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211tll_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tll.values = true := by
  decide +kernel
theorem c1211tlr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tlr.values = true := by
  decide +kernel
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1211tll c1211tlr (by decide +kernel) c1211tll_closed c1211tlr_closed
theorem c1211trl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211trl.values = true := by
  decide +kernel
theorem c1211trr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211trr.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1211trl c1211trr (by decide +kernel) c1211trl_closed c1211trr_closed
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 4559181207
noncomputable def c1212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1212tll c1212tlr
noncomputable def c1212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce3f380ce333bcce0038c0efff403230cbc0e
noncomputable def c1212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cff0cc00f00cf03330cf00f
noncomputable def c1212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1212trl c1212trr
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1212t⟩
theorem c1212tll_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tll.values = true := by
  decide +kernel
theorem c1212tlr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tlr.values = true := by
  decide +kernel
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1212tll c1212tlr (by decide +kernel) c1212tll_closed c1212tlr_closed
theorem c1212trl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212trl.values = true := by
  decide +kernel
theorem c1212trr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212trr.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1212trl c1212trr (by decide +kernel) c1212trl_closed c1212trr_closed
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 5839181207
noncomputable def c1213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c1213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1213tll c1213tlr
noncomputable def c1213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3bc0e333bccefff4c320ff73fd3ff4c0e
noncomputable def c1213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00f00cf033f0cf00f
noncomputable def c1213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1213trl c1213trr
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tll_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tll.values = true := by
  decide +kernel
theorem c1213tlr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tlr.values = true := by
  decide +kernel
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1213tll c1213tlr (by decide +kernel) c1213tll_closed c1213tlr_closed
theorem c1213trl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213trl.values = true := by
  decide +kernel
theorem c1213trr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213trr.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1213trl c1213trr (by decide +kernel) c1213trl_closed c1213trr_closed
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 9679181207
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03cc0cf0cf3830323c3c8f0330c3f40ff13c0f4003100003f0000ccc403fd
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 12239181207
noncomputable def c1215tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f303f3003c303f0c03f003fc0000000f000fc000f300
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d0f0f4fc3d0ccf4303d000c403f103fc4f03d
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261312) c1215tll c1215tlr
noncomputable def c1215trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc30ce0f33833ce00ff430320c3f40cfd0f3f43c32
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf3303cc30f3033cf3330f0ccfc330ccccc00f
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1215t⟩
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tll.values = true := by
  decide +kernel
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261312) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trl.values = true := by
  decide +kernel
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 16079181207
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf0f7ff130f40fdcfc4c310fc40310003c00c0c4ff1
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3fff0ccfceff3b03f3338c32f0c8ffd0ff73fdfff7cce
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 17359181207
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0efff4c32303b3fd33f7cfd0ff4ffd
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3ff033f338fceff3bc33
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 18639181207
noncomputable def c1218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1218tll c1218tlr
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffccfff0ff0fff3ff03f30cfc333f38c32333bcceff38c3f
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1218t⟩
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tll.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tlr.values = true := by
  decide +kernel
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 22479181207
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0efff4c32303b3fd33f7cfd0ff4ffd
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3ff033f338fceff3bc33
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 23759181207
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c8cf23ff7cfd0ff7ffd03f4c3df0f40310003c000fc4cfd
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ffffff0ffc0ffc3ff3fcfceff38cce3fcbff2f33bc33
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 725581247
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3d0c300310003c0000300f1
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333038cce3f3bffdf3f43fd3ff4c32
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 725581327
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f40310fc7ccc3c33f0cff33c0c0030c0cf300000f003f00ff0030c
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce3cc8ccef0cfffd0ff4ffd33f4f3dfcf40fdf3f4c32
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 725581347
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d00c7cccff303f10c33fc0f033f000003c00f303f0c
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c8ffdfff7cfd03f4cfd0ff4f32
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 725581367
noncomputable def c1224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf03030cf303fc00003c00fc0000c
noncomputable def c1224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf7f3d03f4c3dff300310fc7c3d
noncomputable def c1224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1224tll c1224tlr
noncomputable def c1224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3cc800e30380320ff4ffdfff4c32
noncomputable def c1224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33fc38cce3f3bc33
noncomputable def c1224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1224trl c1224trr
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1224t⟩
theorem c1224tll_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tll.values = true := by
  decide +kernel
theorem c1224tlr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tlr.values = true := by
  decide +kernel
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1224tll c1224tlr (by decide +kernel) c1224tll_closed c1224tlr_closed
theorem c1224trl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trl.values = true := by
  decide +kernel
theorem c1224trr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trr.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1224trl c1224trr (by decide +kernel) c1224trl_closed c1224trr_closed
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 725581387
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03d03fc4003d000c4000c03c3000f1ffc03fc000fc03f0000000030000f003f3c0
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33030ccfc33000cc3c0e0cf38f0330f0c803fd0c0c830fd3f0f4ff3d0f3f4300e
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 725581447
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d3fc7ff1f3c7c3133c43f1fcf033c3cf0c3c0003c00f0f0031
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fce30c8ffdfff7cfd03f4cfd0ff7c32
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 731981207
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf430fd03fc4f03d0ccf4f3c0000c4f0c000003f0003f30003f1
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc3cce0cf38f03300c380f0e00ff43032030c830ce
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 3295181207
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd03c43f10003c0000c4c3d
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f3bc33003cc0e3ff7ffd30c8cce
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 4575181207
noncomputable def c1229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc733f103fc43ff1000c403f100000f000fc00033f1
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c803fd30ff4c032303f430fdcc0f4f03d003f730fd
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1229tll c1229tlr
noncomputable def c1229trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc33ce3cf3830333003830ce303c803f230fc8f0ce
noncomputable def c1229trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3f0fcfc3c30cf0cc3f330f0c03f300f00c3c0f0f
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1229t⟩
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tll.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlr.values = true := by
  decide +kernel
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trl.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trr.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 8415181207
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f4003103fc4f03dff003ff0000003f00003003f3c0
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cf0333f0ccff330c0c83c320c3f43cfd00ff433ce
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 10975181207
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf430fd03fc4f03d0ccf4f3c0000c4f0c000003f0003f30003f1
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3cf0330cccc3f330c3383cce00ff43032030c833ce
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 16095181207
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf0f7ff130f40fd0fc4cf1f3c40310003c00f0c4ff1
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffc3330fc33f3f38ccef33bc32fff4c32f03bfce
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 17375181207
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf230cbc323ff7cfd0ff7ffd03f4c3df0f40310003c000fc4cfd
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3fff3bcce3f3bc0e3fcbff2333bc33
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 741581227
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf0300ccc33000c0003000f00300c
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7c310fc7031cf33fcc00c4c31
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdffc4c3df0f70fd
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfefff4c32f0cbcfe
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 741581247
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dffc703dcfc7cf10fc4ff1c0c7fcc00c7c0c0003c00f330cf1
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe33f8c32f0fbcfe3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 741581267
noncomputable def c1236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c1236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c1236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1236tll c1236tlr
noncomputable def c1236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c1236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c3333fbcfe30fbc3ec3fb3fe
noncomputable def c1236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1236trl c1236trr
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236tll_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tll.values = true := by
  decide +kernel
theorem c1236tlr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tlr.values = true := by
  decide +kernel
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1236tll c1236tlr (by decide +kernel) c1236tll_closed c1236tlr_closed
theorem c1236trl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236trl.values = true := by
  decide +kernel
theorem c1236trr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236trr.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1236trl c1236trr (by decide +kernel) c1236trl_closed c1236trr_closed
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 741581327
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f43f130f7fccfc33ccc00c7c0c0030c0cf300000f003f00ff00f0c
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33ff8f3233fbc33fff43fd3ff4cfdfcf40fdf3f4c32
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 741581447
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c310fc4c3df3f3ffc0003c00f0f0031
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3233f8ffe3ff7ffd33f7cfd0ff4c32
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 741581467
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffe30cbc320ff4ffdfff7c3e
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 744781207
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfe3ffbffd0ff4ffd30c8cfdf0f40fd0fc4000f00003130f7cfd
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 747981207
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3efff4c32f0c8cfe
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 3311181207
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdf0f40fdc0f4ff1ffc4c3d0fc4cf1f3c40310003c00c0c73f1
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0fbffd30cb3fdf3f43fd3ff4cfe
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 4591181207
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfecffb0fec0c8c32c0f8cfe
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f30cfc33303cccf
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
