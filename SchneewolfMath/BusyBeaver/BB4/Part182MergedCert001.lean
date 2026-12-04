import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def c1129M : Machine 4 := unpackMachine4 18814629217
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0ccf33efc0f8333efccfbf0cdfc0c800f1000c3f0303c334303e
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcffff3fc0cff3c3fff0ff0f3fcf33ffccfff03ffc3cc303f0ccfc00ff
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 18814637217
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c3ef0f8ccd00c3c3003c7ccd
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33fc33ff3ccc3ff0fcf3f
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 18814701217
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3230f83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ffbc3330fccff
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 18814709217
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8c3e33f83fe33f7cfd00c3c3003c7c32
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 18814717217
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc33f0c8c3e33f4030f0c00f1f3f4c3f
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 18815365337
noncomputable def c1134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330f0cfc33c0c00c000c303030c
noncomputable def c1134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc323f33fcc03c7f32
noncomputable def c1134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1134tll c1134tlr
noncomputable def c1134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfffe3cfbf3ef3fbc33
noncomputable def c1134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c1134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1134trl c1134trr
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1134t⟩
theorem c1134tll_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tll.values = true := by
  decide +kernel
theorem c1134tlr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tlr.values = true := by
  decide +kernel
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1134tll c1134tlr (by decide +kernel) c1134tll_closed c1134tlr_closed
theorem c1134trl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trl.values = true := by
  decide +kernel
theorem c1134trr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trr.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1134trl c1134trr (by decide +kernel) c1134trl_closed c1134trr_closed
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 18815365377
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e30fbcf2ffcbc3ef0cbfcc03c7ccc00c0ccc3f33f32
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff30ffcf3ffcff33fffbc3303cfc3f
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 18815365537
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3230fbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ffbc3330fccff
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 18815365577
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff8cfe0ff8ffe03c7c3200c0cfcf3f0c3e
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 19004853257
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d3f300f1c034f3000c0c300cc0ccc
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ccc3f3cffc33c334c3e3cfbf33
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 19004805277
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fec3f8cfe30f83f1c0f80feff303cc3f30ccc00c03f0f3300f1
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcffffcc3f33fcccf33ffbc33f3ccc3f
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 19004805337
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f3cf80f130f8ccc00c030c3f33c33
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 19004813357
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3fc7ff10c37ccc03c70f000c00f033303f1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33fbcfef0cc0ff
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 19004821357
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc30d00c0ccc03c4c3e
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 19004837357
noncomputable def c1143tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ccc03c70f13fc3ff000c03f0cfc0ccc
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc343cdcf3730d3fc7ff10c34f0d
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1143tll c1143tlr
noncomputable def c1143trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ffbffe30f8cfef3fbc33
noncomputable def c1143trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tll.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tlr.values = true := by
  decide +kernel
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143trl.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143trr.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 19004853357
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f3cf830d30f8fcc00c0ccc03c7c33
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 19004893357
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ef0ccc3f03c433d00c0cf033303fd
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 19004901357
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7cf10cf40f100c0cccf330cf1
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30fbc3ef0cfc3f
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 19004941357
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f3cf833d30f8fcc00c0ccc03c7c33
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 19004957357
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffe3cf8cfefcf433d3cf4c3e03c4fccff30ccc00c03f0f3303f1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3fccc0f3ffcff3f
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 19004805377
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f8ffe3cf8c3e0cfbf3e03c4fccff30ccc00c03f0f3303f1
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3fccc0f3ffcff3f
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 19004805397
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333ffbc333cf83f130f8cfeff303cc3f30ccc00c00f0f3300f1
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 19004869437
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcffc3c3cfcf3cf000c3c30fcc03f0
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef334fcdff343f13ff3ffc03c4ccd
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1151tll c1151tlr
noncomputable def c1151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3ccffe3cfbf3e33fbc33
noncomputable def c1151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c1151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1151trl c1151trr
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151trl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trl.values = true := by
  decide +kernel
theorem c1151trr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trr.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1151trl c1151trr (by decide +kernel) c1151trl_closed c1151trr_closed
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 19004949437
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8cfe0fc4cfdf3f4cfcf3f03f000c3c30f0f00f1
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc333ffbffe0fcc0ff
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 19004869457
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330ffc0d00c0cfc03c4c3e
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 19004949457
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3e33f80f100c0cfcf3f3c3d
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 19004805537
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ffbc3330fccff
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 19004805577
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8c3e33f83fef3f00f100c03f033f03f1
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 19004805597
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcc3ef0cfcfc00c0cfc03c7c3f
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 19068853257
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcccd00c030c03c4c3e
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 19068853457
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7f3c00c033c3cf00f1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30fbc3ef0cfc3f
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 19069021217
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c7cf1c3c33f000c3030ccc0031
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcd0c34f0d0034c0df037f0d
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfffef0cff333cfbf3e3c08c3ef0fbcfe
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3f30ffc3f3cfc0ff
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 19070621217
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffff330fcf3ff0cff333cc8c3e3cfbcf3
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 19068869217
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc33fcf833e3cf8cfeff37ccd3f343f100c00f13334c3e
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff303cfcf330fff3f
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 19068949217
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff8cfe0ff8ffe33f7cfd00c00f10fc4c3e
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 19132805217
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffcfef0ccc3e00c00f133fbc3f
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 23100973257
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c4030033000d
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 23100989257
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f800d00c00cc03c4002
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 23101013257
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c4030033000d
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 23101029257
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f800d00c00cc03c4002
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 23101061257
noncomputable def c1169tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19519c71300653671c4c3294d9c71314a53671c4c019497b7130ca525edc4c00000000602e530000180000c00270f14a525edc4c
noncomputable def c1169tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x377d8000ba5ddca000ea6406c0000ba5c5f60002e940000003281529519c7130d8b8000281beee0000a071728003a99
noncomputable def c1169tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 868999437388) c1169tlll c1169tllr
noncomputable def c1169tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x377dbdb3bc532b0f6cef154ac3db3bc5c5f6f6cef1558b8009dbd52b004beed717d812fbb5ddf604beed6fbb8009dbd
noncomputable def c1169tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2fbbc671dcd562ed9c7736fbbb671dcd562f19c773558ba5eddcd52b138cef1717dce33bc5ddf738cef16fbba5eddcd
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 870886620101) c1169tlrl c1169tlrr
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 870805863349) c1169tll c1169tlr
noncomputable def c1169trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x653db3562562e04bda5afbb812f696000cf6cd58ae5a800048eddca0000c08000012f302000a0001238d8b812f696
noncomputable def c1169trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd8bce338ee362ef6ce3b958bbdb38eebeeef6ce3b8ca54e335625294f6cd5880034e33562019538cd5894a54e33562
noncomputable def c1169trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 868990268770) c1169trll c1169trlr
noncomputable def c1169trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x377da5ed9df32b097b677d4ac25ed9dfc5f697b677f77280097d7beef38ce3b80000009797c5ca0025f5c06c25ed9df
noncomputable def c1169trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x377dc6719df32b119c677d4ac46719dfc5f719c677f77db6719df32b0d9c677d4ac36719dfc5f6d9c677c06c46719df
noncomputable def c1169trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29048117727) c1169trrl c1169trrr
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480637757678) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3397990220546) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9c66f6ce338b671025e97b40048000), (unpackWindows 15 3 5 0x1bbef17da95832b00362fbbab17362ea528ca500ca000dbb971728000), c1169t⟩
theorem c1169tlll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlll.values = true := by
  decide +kernel
theorem c1169tllr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tllr.values = true := by
  decide +kernel
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 868999437388) c1169tlll c1169tllr (by decide +kernel) c1169tlll_closed c1169tllr_closed
theorem c1169tlrl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlrl.values = true := by
  decide +kernel
theorem c1169tlrr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlrr.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 870886620101) c1169tlrl c1169tlrr (by decide +kernel) c1169tlrl_closed c1169tlrr_closed
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 870805863349) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trll.values = true := by
  decide +kernel
theorem c1169trlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trlr.values = true := by
  decide +kernel
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 868990268770) c1169trll c1169trlr (by decide +kernel) c1169trll_closed c1169trlr_closed
theorem c1169trrl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trrl.values = true := by
  decide +kernel
theorem c1169trrr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trrr.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29048117727) c1169trrl c1169trrr (by decide +kernel) c1169trrl_closed c1169trrr_closed
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480637757678) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3397990220546) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 23101093257
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e0ff43c233f803d03c43f1033003003c03f00f300fd
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 23101101257
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c4030033003d
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 23548965277
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10008f31fcc40f1c33033100c300c0333331
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc3e030f0c33f0bfc2f3083c2cf0803e
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 23548965297
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc50100638000079b1c38e00001e6c55c38000b7a11c55c00b4d8440000000000c00e35c000003000157002d3611000060002de4c
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xe35500000b0e70e38000835e4000000b4c6020001400002c38e38d0000d57101571345654e5c55c4d15953918e34000355c4018e00020d79
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1293260057) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1570e0006ce7a0157002e13989c55c00b84e6200018001b39e800152d345c5a38e3400007088018e00b4d13670e3802d344d957152d345c5a
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xe38d0002d35755c38b4d158ed57180002e14f18e34000b4d5dc39e00001b2f38e780000200c00000002d3170067800006cbc00062d34563b
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 109530255984643) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 109457241545762) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 6 0xb4cb4d10002c0000), (unpackWindows 11 3 6 0x1c55c01571571500055570e70e38018e38e34638d000180000), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1293260057) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 109530255984643) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 109457241545762) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 23868965297
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf002003083031003c4f0f10033003cc000c3c030000300fcc
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc00ff3c3fc03ff0cff8003303f08303efc0f8003f
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 23100965357
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x95a009819256995e0648dc2597970d71765e5c8dc5d9797001802502c0066578130d70000e240000000c025500003008dc0003890d70965e5c
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x258c03a57100d65e95c4d957823698e55e08da403403a5718e50038d44d949823690002503464001780d193650038d46394982369
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x8e55d969ea58c025c8236525969ea394965a7a3655d969e8d9400143a8e500050e801400090e00024b180800174c6029630002438034025c42
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0xd9595d98f8e5657663c00195d337365009663e39402598f00d5d95e5a58d76579696365772080349657969632595e58000024b17
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 899013762) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 161289315697) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 6 0x5d9259657009000), (unpackWindows 5 2 6 0x8e536596300d000), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 899013762) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 161289315697) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 23228965397
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f830303c403003303c2
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 23101013437
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80ff0f08fcdff34c3ef3340f13334ffcf3f03fcfff03cd
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 23101061437
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7e17cf44f8510001c5d13e14400070f44f8510072165745f3c85f8595d17cf1c85f3d13e14401c8513d17cf001a100001f2c85f8400007cb0685f000003000000000000c009146000003007e17c00000c0217e144f45f3c
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x31404684d0000090d7e17cb553859217e155365f5c7217cb55385921349000005017e17c000b855217e100b55f4c00018000b8551c85f4d95e1447e17d744f8510001c4d95e1447e17d36578510072155365f5c
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 501786885742916) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1c8513d13dfa17e144f44f7e85f8554d95cd8000065745c1a0068554d95cd8000044f45c722456c00002c38000000b546020001400002c3a17e10000cd7d3491400036c6401a10000cd7d349140000180a134900b55316
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7217d3657461df85f4d95d1877e17d744f461c001c5d13d1877217d744f461c00064d95d1877217cf44f461cd2450002d56f00070f44f461c684d2d54d92785f8595d13df800000002d5177e134b553649df85f3d13d187
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7840017436542) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 554484572883213) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x55365365700b54b5536574513d15d13cf44f0002c0000), (unpackWindows 12 3 6 0x85f84072100685f85f7217c001c7e134684d84d240006349140000), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 501786885742916) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7840017436542) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 554484572883213) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 23101093437
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c230f8cfdfff00f1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 23101101437
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e33f8ffe3ff7ffd33f7cfd0ff43c2
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 23100989457
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfc20f0b3c230fb0f130370fc00c00fc03c7002
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 23101053457
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdf76f6d7ad000c55b5eb4df76b8bfad000c3db5eb4c776f6d7ad0dd9800048cdf660001230ddd8000180000000006012530000180df7600006031ddae2feb4
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18ec5eddd5eefb17b775406e8000dadeefa00036b7bbe8171dbdecd20000a040000003281df7756d7ad0003000bec4df76002fb126928003b99
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3426802687668) c1182tll c1182tlr
noncomputable def c1182trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeefb17b6b3800036adc62ecd205c5e5800036adc1a01bb17b6b380000171302000a000163bbbe80039edeefadab775406e80039ed9a4a0000c0925b800058e
noncomputable def c1182trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31ddd5b56f7df7756d5bdf1ddbdb56f7df76f6d5bdc00c55b56f7df66b8bda9e692800b8dfeefadab6bb8000000b8973766b8bda9c0033db56f7
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107028863726) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107028864469) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab6af6d40b8ae2f6d5b17b40058000), (unpackWindows 12 3 5 0xeefa0c7406eefbbc77600637d99bb3ecd2001a6928000), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3426802687668) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trl.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trr.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107028863726) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107028864469) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 23101093457
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 23101101457
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e3ff43c233f8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 23101117457
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 23100965477
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403003f03c2
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 23804965497
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83c230f80fe0ff0ffc00c00fc33f00f1
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ff83f330fccff
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 24188965497
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f83c230f80f100c00fc0ff03f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0ff8ffe0fcc0ff
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 23101133257
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30f80ffcf08c020f08fc203340f1c3c403100c000cc0c70cd
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 23101133277
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03ff3c230083c23f0b0cdc3c40cdc0c4030003003103c4002
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 23101133357
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30f80ffcf08c020f08fc203340f1c3c403100c000cc0c70cd
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 23101133377
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c000c00c40f1
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03ff3c2c008c020f08fc2
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 23101133457
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10334c3100c003cc0c40f1
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcfc2f0083c2cf0bfc2
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 23101133477
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08c3ec3370f1033703100c003c03c4c02
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 23101141217
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30f80ffcf08c020f08fc203370f1003703100c003103c70cd
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 23485149217
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fcc3e0cf8f3e03343c200c033003c403e
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 24125149217
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf83cd0f083f100c03f003c40cd
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fcffe03f8cfe0ff80f3
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 23165157217
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e000c03f03340c200c00f100343c2
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 23805157217
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc3c230f803300340cd00c0c3003c40c2
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 23101181217
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cdfcc40f1c3c4331ccc4c3100c3031f0c4f31
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc2ff08c3ef3083c2300bc02330b3c2
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 23101189217
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e033403003c4302
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 23101213257
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08c3ec3f70f103f703100c0c0c03c4c02
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 23101213277
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03ff3c230083c23f0b0fdc3c40fdc0c4030303003103c7002
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 23101213457
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7c3100c0c3cc0c40f1
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcfc2f0083c2cf0bfc2
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 23101213477
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03fcfc20f0b3c2ff08c0203f70fd03c403030f3031c3c7c02
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 23101221217
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40f100c3031f0c70f1
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcfc2f0083c2cf0bfc2
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 23101229217
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03f403003c43c2
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 23485237217
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3f0ff83c33cfcf3e0f08c3e03f40300cc00f10ff40fe
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 24125237217
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0ff43c230f83f100c03f003c40fd
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0ff8ffe0fcc0ff
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 23549333217
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0f08fc2c0f830d00c033103c4cc2
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330c3c33f0c3fe3cf80fec3fb3fe
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 23549413217
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb33e0f08fc2c0f83f10cf433100c00f003c4cc2
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccc30f0cfc30ffb3fe03fb0fe33f8ffe
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 23805285497
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f3ff83f303fccfe30f80fe03c403033f0ffc0f083fe
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 23102013237
noncomputable def c1213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc003300c0330ff000c0cf0f3c3ff0
noncomputable def c1213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc4fccf3303cccf33fcc
noncomputable def c1213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1213tll c1213tlr
noncomputable def c1213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4f3dc3c433dccf7f3d
noncomputable def c1213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcfc2f3083c2cf0bfc2
noncomputable def c1213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1213trl c1213trr
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tll_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tll.values = true := by
  decide +kernel
theorem c1213tlr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tlr.values = true := by
  decide +kernel
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1213tll c1213tlr (by decide +kernel) c1213tll_closed c1213tlr_closed
theorem c1213trl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213trl.values = true := by
  decide +kernel
theorem c1213trr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213trr.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1213trl c1213trr (by decide +kernel) c1213trl_closed c1213trr_closed
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 23102013257
noncomputable def c1214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3333cccf3c0ff000c0c3033c3ff0
noncomputable def c1214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4f31c0c4331ccc7f31
noncomputable def c1214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1214tll c1214tlr
noncomputable def c1214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdccf4f3dfcf70fd
noncomputable def c1214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff08c3e03ff3c2330bcc20f08fc2
noncomputable def c1214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1214trl c1214trr
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214tll_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tll.values = true := by
  decide +kernel
theorem c1214tlr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tlr.values = true := by
  decide +kernel
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1214tll c1214tlr (by decide +kernel) c1214tll_closed c1214tlr_closed
theorem c1214trl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214trl.values = true := by
  decide +kernel
theorem c1214trr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214trr.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1214trl c1214trr (by decide +kernel) c1214trl_closed c1214trr_closed
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 23102013297
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4ccc00c0cf03fc0fcc
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc0ffc3fcc3e33083c23f0b03f
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 23102013457
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f13ff3ffcf0c7c3c33f0cf000c3c303fc3cfc
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80ff33083c23f083fdfff4cfdf0f433df3f7c02
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 23102013497
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33080f10cf43fd33f0ffc00c0cf03fc0331
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcffe3f08c3e33fbc3f
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 23486021217
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0833d33083c203c4cf100c03300cc4ff1
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c303fccfff3f83fef0f8f3efcfbffe
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 24126021217
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c23f08ff10cf4cc203c4cf100c03f00cc43f1
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccff0ff8ffef0f8cfef3fbffe
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 23102565237
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffff2cfc8ff230f80f1c3c4ccc00c300cf3303f2
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 23102573257
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffff2cfc8ff230fb0f1c037ccc00c0ccc03c43f2
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 23102581257
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c037ccc00c3c303330031
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcff230c83f2cfcbff2
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 23102613257
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80ff03343f230f80f1c03433000c0c30333330d
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 23102621257
noncomputable def c1224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4fcc3333cccff33ff0f033f3000c3c30f3c3f0c
noncomputable def c1224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30340f1c3c4f31f0c7331fcc73f1
noncomputable def c1224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1224tll c1224tlr
noncomputable def c1224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cbc32ff34c323ccbccdcf370cd3c37f0d3334fcd
noncomputable def c1224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3ff80ffc3fcc3e3cf8ff20fcb3f2ffc8cfe
noncomputable def c1224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1224trl c1224trr
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1224t⟩
theorem c1224tll_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tll.values = true := by
  decide +kernel
theorem c1224tlr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tlr.values = true := by
  decide +kernel
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1224tll c1224tlr (by decide +kernel) c1224tll_closed c1224tlr_closed
theorem c1224trl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trl.values = true := by
  decide +kernel
theorem c1224trr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trr.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1224trl c1224trr (by decide +kernel) c1224trl_closed c1224trr_closed
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 23102653257
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c0f7cccc0c40f13033c0c00c0c30f0c0ccc
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff2ffc8c3e30c83f2c3f4cfdf3f73f2
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 23102661257
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1c3c703df330c3100c3c303333c31
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffc8c3e03ff3f2f3f7c320fc8ff2
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 23102693257
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e0ff73fd0fc8cfe
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 23294565277
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e330c3f200c0ccc03c703e
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 23934565277
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c3ef0fb0fe03c43f200c0ccc3f3303e
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff33cc3f3cff8ffefff8ff3
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 23998565277
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfec0f8c3ec3f80f100c0ccc3f303f2
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f3ff8cf33fcc0ff
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 24126565277
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83f10fcb03e0f30fcc00c03f033300f1
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f33fcc0ffcff8ffec3f8cfe0ff8cf3
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 24254565277
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ff33cc3fecff83f330f83f2c0f8fcc00c0ccc03c70fe
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 24318565277
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccf3c3fb3fe3fcc3f2c0f8fcc00c0ccc03c4c3e
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 24190565297
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8ff2ffcbcf20fc4cf20fc8cf1ff300f1f330030f030ccc3f33cf1
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0ff0330fccffe33f83fefff80ff
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 23102581357
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c4030333030d
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 23102669357
noncomputable def c1236tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x9dd009899277595e26495f2598170d7d76605c95f5d9817001c02502c0076578930d6c000e240000000c0275400030095f0003890d7c96605c
noncomputable def c1236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x279403a77d00d6609df659c98a5753675e295d659d78a575967003955403403a76d0002503474001788d1d3670039554d9c98a575
noncomputable def c1236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c1236tll c1236tlr
noncomputable def c1236trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x9675d9760a794025f8a367259760a59c965d823675d97608d9c00153a96700054e801400090e00024b1c0800174c7029e50002438034025b42
noncomputable def c1236trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0xd9d95d997967657665c00195d337367009665e59c02599700d5d95e7a79576579e9e56577e2803496579e9e52595e78000024b17
noncomputable def c1236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 899014538) c1236trl c1236trr
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170013501309) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 6 0x5d9259657009000), (unpackWindows 5 2 6 0x9673679e500d000), c1236t⟩
theorem c1236tll_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tll.values = true := by
  decide +kernel
theorem c1236tlr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tlr.values = true := by
  decide +kernel
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c1236tll c1236tlr (by decide +kernel) c1236tll_closed c1236tlr_closed
theorem c1236trl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236trl.values = true := by
  decide +kernel
theorem c1236trr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236trr.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 899014538) c1236trl c1236trr (by decide +kernel) c1236trl_closed c1236trr_closed
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170013501309) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 23550565377
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc303fc33e0fc8c3e3cf833103c7f0c00c3c0c3330cf2
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 23102581437
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d00c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffc8c3e03ff3f2f334c320fc8ff2
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 23102613437
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80ffff343f230fbccd0f340f13ff3ffc3334fcd
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 23102629437
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f0f03c3ccf0ff3cff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333e0fcf800ff3ff3403f2003c4f0cd3cf34303e
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 23102661437
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03ffc3233f7cfd0fcbc3103c7c3c00c3c3033f3c3d
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 23102669437
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7c8133bb4cdf204ceed337cbdafbb401f336beed337ccdafbb401f20002e9337c8000ba400000000600f9b8000180be6e000060007cbdafbb4
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7c80035ddcdf2000d774003b5edcd4000e99b73500000003281000e0027310f9b8009cccbe6ed7b72f0f9ba66dcbcbe6e99b72f2f9b8009ccc
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072590412988) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf9bcdaf6e6be6f36bdb98f9bbdaf6e6be6ef6bdb98003cdaf6e63e56000123af95800048e0000f6d4e080004db5382000a0001238003bdaf6e6
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7ca66d7dfcdf299b5f7f37c80099af01f2d7b5f7f37cb5ed7df0000d7b6a7c000266da9f3e6e04cdb9af9b81336e60000002625c07c80099af
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940783334) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1250178) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4ce6d7bdaf4cdad7b40048000), (unpackWindows 6 3 5 0x337c80f9be6e7cdc0038000), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072590412988) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940783334) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1250178) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 23102693437
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f80fff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 23102701437
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fc3f20ff4ffdfff4c3e
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 23102709437
noncomputable def c1245tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f6d7c72f33bc8003ab401f601b72f379d806dcbcde6a000123007d8000cac0000000060335480001803ef20000600fbc8003ab4
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04003800bdcc000e36bf770003be2fddccef236bf710fbcbe2fdc401f717c72f379dc5f1cbc3ef236bf7133bcbe2fdc4
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821906369724) c1245tll c1245tlr
noncomputable def c1245trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ef2d7c5fbb3bc806d7d6000e01b5fb8003b5f17ee000117dce08002800058e01f6000db9400001733820000d7dce08fbc806d7d6
noncomputable def c1245trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xde76f8be39c07d8daf8e7de7636be39c07dbe2f8e70000002e65c0000dafb9f000f17c5fb8fbcc5f17eecef317c5fb80003e2fb9f
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555349960686) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821044512421) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8be2d7c5f178daf00da002c0018000), (unpackWindows 7 3 5 0x1bcec07de7793ef3bcd40038000), c1245t⟩
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tll.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlr.values = true := by
  decide +kernel
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821906369724) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trl.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trr.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555349960686) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821044512421) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 23102581457
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f1c3c700df3f003100c3c3033f3031
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffc8c3e03ff3f2f334c320fc8ff2
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 23102621457
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d00c40f10037ff033f3f3000c3c30f3c0ffc
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80ff3cc83f230f8fcdff34ccd3c37f0df334c32
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 23102629457
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c403033f3c0d
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 23102653457
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03ffc3233f7cfd0fcbc3103c7c3c00c3c3033f3c3d
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 23102661457
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80fff3f7c320fc80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 23102693457
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c403033f3c3d
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 23102701457
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c0cfc3ff03f1
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e3ff7ffd0fc8cfe
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 23102709457
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe0fc8c3e3ffbc3df3f4ffc00c0cfc03c7ffd
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 23166565477
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c43f230f83fc00c00fc33f0ffc
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffef3f83fe3ff83c3
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 23294565477
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03fccfffffbcfe0ff83c3f0f83f230f8ffc00c0cfc03c40fe
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 23358565477
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f0c3fefff80fff0f83f230f8ffc00c0cfc03c7cfe
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 23486565477
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83f230f8ffc00c033033f00f1
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33ffffefcfbcfe0ff83c3
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 23550565477
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc43ffc3fff033fc000c030fc3c3f0f3fc
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f8f03efc0f83ff200fc833f203fc8303e
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1258tll c1258tlr
noncomputable def c1258trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff83ffe3fffbf3fe00ff833fe3cff80ffe
noncomputable def c1258trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0fff0fffc33ff003fc30ff3c3fcf3ff
noncomputable def c1258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c1258trl c1258trr
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258trl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258trl.values = true := by
  decide +kernel
theorem c1258trr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258trr.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c1258trl c1258trr (by decide +kernel) c1258trl_closed c1258trr_closed
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 23678565477
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf80f100c0cfc3ff03f2
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fc3030ffbffe000c3c3
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 23806565477
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fefff80fff0f83f230f8ffc00c0cfc03c7cfe
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 23934565477
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3ef0f80f100c0cfc3ff03f2
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30ff8ffefff80ff
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 23998565477
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fefff80fff0f83f230f8ffc00c0cfc03c7cfe
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 24126565477
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc43f230f8ffc00c03f033f00f1
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffef3f83fe3ff83f3
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 24190565477
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc8c3ef0f80f100c0cfc3ff03f1
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30ff8ffefff80ff
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 24254565477
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fefff80fff0f83f230f8ffc00c0cfc03c7cfe
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 24318565477
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fefff80fff0f83f230f8ffc00c0cfc03c7cfe
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 23102565497
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fffffc0ff3ffbc3ff3fc3f230f8ffc00c0cfc03c4cfe
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part182

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def c1268M : Machine 4 := unpackMachine4 23102581557
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f1003700df3f003100c3c3033f00f1
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcff230f80ff30c83f20f373cd3f373f2
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 23102661557
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03ffc32f3f43fd0fc80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 23550565577
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2fff033103c7cfc00c3c3c33f0ffc
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc3fe3fc8c3e33f8ffe
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 23102733237
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffff2cfc8ff230f8ccdf3340f100c300cc3c43f2
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 23102733257
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c300c00c40f1
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcff2f0c83f2cfcbff2
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 23102733277
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c300c30c40f1
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcff2f0c83f2cfcbff2
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 23102733337
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccd0fc8c3ec0300f100c0c3000300cd
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 23102733357
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc320fc8c3ef0c40f100c300c30c4ccd
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 23102733377
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc320fc8c3e03c4ccd00c300cf0c4c32
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 23102733437
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703c00c0c3000f00f1
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcff2f3343f2cfcbff2
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 23102733457
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03fcff20fcb3f2ffcbccdc3c4ccdf0c4030c0f0c3103c7c32
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 23102733477
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03fcff20fcb3f2ffc8c323337ccd03c4030c0f3c31c3c7c32
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 23102733537
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fc3f233343cd3f34c3e
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 23102733577
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x3140474895e3cc1d265b8f32b99b6656cae65d995b319976656cc666d995b2fa095e364ae6009857319802615c1d00003c900000003007d40000c03150000300bdc0003c92fa196e364
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xc6f6d9a2571bd766895aef6d9a256fc596e68dbf12579a347ad96e68daef5d9a2571bc025c85bf1003b546bbc025c85bf100050f401d7cd2350076f348d477c00143d1df003b5447ac95e68d
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 469913645) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xc6f5e3c68afc5996f9aaef5e3c68afc4986f9a007257cdf87ac986f9a1eb665be6abbc03f1720075e3ad2801db8eb4ac6d00024380033347020050002439fb400090e00700f7d0b1bc03f172
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x2fc5b65bbfbf15d96efc7adb65bbfbf10095edc001bccd1f1df0095edc7ad765bbf0000092c5ebbd96d9c6c6f65b671abbc95d9c6c6f6e3c68801d96f3aec6f25767180017ccd1f
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187866608034) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 9619202) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x6f35f365b6d95d9257009000), (unpackWindows 7 2 6 0xbf1c6faef1eb1df007000), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 469913645) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187866608034) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 9619202) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 23102741217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33700d33340f100c0031f0c70f1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcff2f0c83f2cfcbff2
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 23166757217
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbccd33cbc0d00c00f1c3c4ccd
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc3ecfc8ff2ffcb003
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 23486757217
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf0340cd33340f100c0c30f0c0c0d
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03fc0fcc3e33cbcf20fcb003
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 23806757217
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c334ccdf334c0df0340f100c0c30c3c40cd
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03f3fcbff2f3c83f2cfc8c3e
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 24126757217
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcd03c7c0d00c0cf0f3c0ccd
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03ffff2f3c83f23fc8c3e
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 23102773257
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c40300c30ccd
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 23102773277
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f80ff03c8032f0c83f23037c3103c430c00c000c30c4ccd
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 23102773357
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33320fcc833cd3ffc430cd0ff3400f13c3c40f0c000c0030c030c4f3f1
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ffffff800ff3cffc33fefcffbf03e03fc8303efc3f83ffe
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 23102773377
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f800ff030c8f0f200fc800f1fc034030c000c0f00c0ccc430cd
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 23102773477
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fccf23337c320fcbc3103c7c3c00c0c3c0cf3c0d
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 23102781217
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33320fcc833cd03c3430cd0ff34f3f13ffc400f1000c00c313c3c4030d
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ffffff800ff3cffc33fefcffbf03e03fc8303efc3f83ffe
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 23102813237
noncomputable def c1293tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb37204be91007c812fa44a37204be912d4b012fa443e680026cf1b9a0009b3ccd2c04be9128dc8000a24cd2c000289007c8000a246e6800006000000000180a5a80000600f9a0000180b52c000289296a0009b3c
noncomputable def c1293tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b9a25f1b4ca5a897c6d30f9a25f1b4cb37338ce91007cce33a44a37338ce9132dcce33a44b52d38ce912cdcbe33a44cb72f8ce91007cbe33a44b52cf8ce91334b3e33a44a372f8ce91334b4e33a44
noncomputable def c1293tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495165098564) c1293tlll c1293tllr
noncomputable def c1293tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa59b19c7336d46c671ccdcd1b19c7335b96a5f1ccda59a97c7334f96a5f1ccd000f19c7336d46a5f1ccdcd1a00272f4003a5f1ccd000e00272f4f9a4671b4c6e6919c6d300000003281b51a00272f7346a5f1ccd
noncomputable def c1293tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d4b3e336d23e560001239b95800048e000a00012380003e33382000138cce0a965800048ecb72000d7468dc80035d1b372000d74734b00035d16e5b19c7336d4b00035d101f2000d744000012f382
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071265553613) c1293tlrl c1293tlrr
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2846026570572) c1293tll c1293tlr
noncomputable def c1293trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6e68f8cdb6a96a3e336da3e68f8cdb68f9a012f6dacb7338cdb4a96a012f6da6e6804bdb6a8dcce336d2cd2d38cdb4807cce336d2cb72f8cdb4807cbe336d2a372f8cdb4acdcbe336d2b52d38cdb4acdcce336d2
noncomputable def c1293trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ce338e63e5af8ce399b96be338e6cd1af8ce398003be338e6b51af8ce39a966be338e63e5a04be39b346812f8e6a59a04be398003812f8e63e6938cdb69b9a4e336dab51a04be399b96812f8e6
noncomputable def c1293trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2846034704090) c1293trll c1293trlr
noncomputable def c1293trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf9a25f19b7cb720025ebe96a25f19b7a3720025ebf34b00097af01f20025ebecdc80097af000119c667c0000009797000097c667cf96ce338e6cd1b38ce39a966ce338e66e5b38ce39ad4b00097af
noncomputable def c1293trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32dcc6719b7a37319c66decdcc6719b7cd2d19c66ddb9a46719b7b52d19c66dc07cc6719b7a5a919c66decdca5f19b7cb7297c66dc07ca5f19b7b52c97c66df34b25f19b7a37297c66dcf9a46719b7
noncomputable def c1293trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1896804719031) c1293trrl c1293trrr
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3111383152870) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3524891195090) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cdf19c6714be204bc0048000), (unpackWindows 16 3 5 0xcb7366e68dc80f9cd2d6a59b9a1f34a5a8dcb4f96d2cdcd1b6a340038000), c1293t⟩
theorem c1293tlll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlll.values = true := by
  decide +kernel
theorem c1293tllr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tllr.values = true := by
  decide +kernel
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495165098564) c1293tlll c1293tllr (by decide +kernel) c1293tlll_closed c1293tllr_closed
theorem c1293tlrl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlrl.values = true := by
  decide +kernel
theorem c1293tlrr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlrr.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071265553613) c1293tlrl c1293tlrr (by decide +kernel) c1293tlrl_closed c1293tlrr_closed
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2846026570572) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trll.values = true := by
  decide +kernel
theorem c1293trlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trlr.values = true := by
  decide +kernel
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2846034704090) c1293trll c1293trlr (by decide +kernel) c1293trll_closed c1293trlr_closed
theorem c1293trrl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trrl.values = true := by
  decide +kernel
theorem c1293trrr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trrr.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1896804719031) c1293trrl c1293trrr (by decide +kernel) c1293trrl_closed c1293trrr_closed
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3111383152870) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3524891195090) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 23102813257
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c0cc0c40f1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcff2f0c83f2cfcbff2
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 23102813277
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c0c30c40f1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03fcff2f0c83f2cfcbff2
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 23102813337
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f43f230fbc0c00c000c30300f1
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 23102813377
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c4030f030cfd
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 23102813457
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0c83f230f80f100c3c3cf0c4cfd
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 23102813477
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0c83f230f80f100c3c3cf0c4cfd
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 23102813537
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e33f4ffd0fc8cfe
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 23102813577
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe0fc8c3e3ff80f133f7cfc00c3c3cfff0ffd
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 23102821217
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0c83f230fbc3d00c3c3103c4cfd
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 23486829217
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83f230f8cfd00c033003c4ffd
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33ffffefcfbcfe0ff83c3
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 24126829217
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3ff43f230f83f100c03f003c4cfd
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffef3f83fe3ff83f3
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 23102837217
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fffffc0ff3ffbc3ff3fc3f230f8cfd00c00f13ff4cfe
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 23102853357
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4cfd0fc7c3d0cf4fcc0cc4ccc00c00f00f300f1
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3e33f8ffe0fc8ff23ff7ffd33c8c3e
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 23102853437
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f80fff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 23551045217
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe3fc8c3e33f8cf200c033103c43f2
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3f03ffcff
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 23807045297
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff8ff230f8cfe03c4cf200c0ccc3f303f2
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0ffc3f03ffcff
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 23807045477
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fefff80fff0f83f230f8ffc00c0cfc03c7cfe
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 23807045497
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8c3e33f80f100c0cfc3ff03f2
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcfc3f03ffcff
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 23807845297
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc3f3c0ff0ff3fc8cf20fc8fcc00c0ccc03c4c3e
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 23807845497
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fc3f3f0ffcff33f83f230f8ffc00c0cfc03c4ffe
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 24444813257
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c4030033000d
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 24444837257
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0c00d00c00cc03c4c3e
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 24444853257
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c4030033000d
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 24444877257
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0c00d00c00cc03c4c3e
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 24444917257
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd33c403d03f43cc00c303003300f1
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3ff0f8c030f0c0ff
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 24444933257
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fccfe0ff4c3e3ff803d03c43f1033003003c03f00f300fd
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 24444941257
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c4030033003d
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 24445125277
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c0c40f1c3c70cc00c000c0330031
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcf0cfc303ff0c300f8c3e030c3c3
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 24446725277
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcc3ef0c803e030fc3103c40cc00c000c30c4032
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 24445125377
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c40300330302
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 24446725377
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c3f3fbffe03fcc3e3fc433203c403003303cc33c7c3e
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 24444949437
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff3ffbffef3f4c3e0ff83c3
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 24444837457
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c3c00c3c33f0f0f130370fc00c00fc03c4c3e
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 24444917457
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cf130f4cfd0ff00f100c303003f0cf1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0fbc030f0ccff
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 24444933457
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f0c3d
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 24444941457
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fccfe3ff4c3e3ff8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 24444949457
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3d00c00fc03c4c3e
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 24444957457
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f0c3d
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 24444805477
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0ff03c403003f0c3e
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 24508981217
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03fccfff0f8c0230f83c30334cf1003403100c303003c43cd
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 24510581217
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc0340f100c3c3000c70f1
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c33334c3230fb3c3
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 24508989217
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e030c3c3033400200c00f1003403e
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 24510589217
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc03e30f80c300340cd00c0c3003c4032
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 24508997217
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200340cd0f340f100c303000c4cf1
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ff33fc3c3f0f8003030c03f
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 24510597217
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd30cb00d03370cd03c70f100c3c3000c400d
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc300ff03f330c3c3000c0c3c30f3c3
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 24508877217
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0c0c3c3033403003c4c3e
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 24509061217
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f4cf1f3c7c3100c303003c4c3d
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0f83c3fff7c0230f80ff
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 24510661217
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303ffc3233f7cfd30f8c3df0f7c3100c3c3003c40fd
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 24508909217
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0ff03f403003c4c3e
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 24508917217
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f03f403003c4c3e
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 24828965237
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc7ff31f3cc43f31cfcc40f31c3cc4c0cc000c3000cf0330cf31
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffc0f0cc3c3f0f0ff3c20c0fb33c2c03c433c23cf0803c3
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 24828965277
noncomputable def c1345tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc733313ccc7c0cc000c3c00c303303331
noncomputable def c1345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4ff31ffcc43f31c3cc4cf31f3cc73f31
noncomputable def c1345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1345tll c1345tlr
noncomputable def c1345trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f8f3c2fcf0833c2c0008f0c2fc30b33c2
noncomputable def c1345trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ffc3c3003ff03c33030fc0c300f0cc3c3
noncomputable def c1345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1345trl c1345trr
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1345t⟩
theorem c1345tll_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tll.values = true := by
  decide +kernel
theorem c1345tlr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tlr.values = true := by
  decide +kernel
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1345tll c1345tlr (by decide +kernel) c1345tll_closed c1345tlr_closed
theorem c1345trl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345trl.values = true := by
  decide +kernel
theorem c1345trr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345trr.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1345trl c1345trr (by decide +kernel) c1345trl_closed c1345trr_closed
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 24828965357
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7f310cc4f3103c73cc30c700c00c3030c333c31
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcc3ef0f8fc2330bcc2ff083c3
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 24828965377
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c020cc40f133c700cc3330f000c3030cfc33cc
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3c303fccfff0fbcfe3308fc230fbffe
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 24828965557
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c4cf13fc73fc00c303cc3f0331
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffe30fbc3ef3f83c3
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 24828965577
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fccc23f08c3ecff033100c303cc3f00f1
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 24829173217
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc340f1c034f3000c0c300cc0331
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0f0cfc2c3373cd3308c3e
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 24829253217
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c43f1c0f4ff000c0cf00fc0331
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff83c303fcc3ecff4cc23f08cfe
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 24829333217
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c33f0f3fe3cfb0fe330cc3e3f0b03e0c340300cc40f1330b33e
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 24829413217
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cc23f0b03e03c43f100c00f00cc433d
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c33f0c0ffcff8ffe3cfb0fe33f8cc3
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 24829493217
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffc0ffc3ff03f0f0cfc3ccfcf3e3f08c3e0c340300cc40f13308cc3
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 24829573217
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8cc23f08c3e03c43f100c00f00cc433d
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f0f03f3ff8cc30f0f33f
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 24829765457
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08ff133080f100c033c0cc4cf1
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c3f0fbcfefff80ff
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 24830565337
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e0f0cff203c4cf230fbfccfc33cccf0300300030c0c3c30331
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 24830565377
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcc3e33c8ff23cfbfcc0cc7f0c00c3c0cf3300f1
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 24830565397
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cf8ff230f83c303c7fcc0cc7f0c00c3c0cf330cf2
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 24830565477
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03efc3f833f20ffc8303e3fff00f31000c0f0fc3cff000f1
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff003fcf0ffffff803c303f0c33ff
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 24830565497
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c303f0c33f20ffc8303e3fff00f31000c0f0fc3cff000f1
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff003fcf0fffc3fff3ff
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 24830565537
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff83c303fcc3e0fc4cf23fc8cfe
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 24830565577
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33f83c333c833103c7cfc00c3c3cfff0ff2
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 24830565597
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcc3e0f0ccff33c833103c7cfc00c3c3cfff0ff2
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 24830885217
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03ffffe0f0ccfff0f8ff230f80f100c033133cbcfe
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 24831045217
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0f0cff230f80f100c033133cbc3f
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 24893125217
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffe0f0c0ff0c08c3e00c00f10fc4cfe
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 24894581217
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3430cd00f3400cd00034c00dc033400f1000c70031ccfc000303c0c033f03cfc300f1
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff30f0c00ff00f0c3f320c0fb03c3c3cc8303203cc8cfcd03f370fcd0ff34cf32
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 24894661217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f4ff000c3c3033c3c31
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0fc320ff4ffdfff4332
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 24894725217
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03ffffe0f0ccfff0f833230f8cf100c00f13fc7cfe
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 25084813257
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcff30fcf3f3ffcf0f1c037ccc00c0ccc03c4c3e
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 25084853257
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff0334c3e3cf80f1c03433000c0c30333330d
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 25084877257
noncomputable def c1373tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc0cc3030cc3c330f330000c0f030fc0c3f330
noncomputable def c1373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334c30df0c34c00d003c4c0f1333c7c00d
noncomputable def c1373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c1373tll c1373tlr
noncomputable def c1373trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc330c0ccf0330f0cf303e0f334fccd0c0fb333e
noncomputable def c1373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc0ff033fc333f00fcc33f300cfc00ff
noncomputable def c1373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1373trl c1373trr
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1373t⟩
theorem c1373tll_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tll.values = true := by
  decide +kernel
theorem c1373tlr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tlr.values = true := by
  decide +kernel
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c1373tll c1373tlr (by decide +kernel) c1373tll_closed c1373tlr_closed
theorem c1373trl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trl.values = true := by
  decide +kernel
theorem c1373trr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trr.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1373trl c1373trr (by decide +kernel) c1373trl_closed c1373trr_closed
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 25084917257
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4c3e33f703dc3f7cfd03c4fccff30ccc00c3c30f3330f1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 25084933257
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe0ff73fd30f8ffe
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 25084941257
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd3fc703dc3f40f100c0ccc3f30cf1
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f3f0fbcfefff80ff
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 25085125277
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f1c3c7002f33003100c3c0c3333031
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f330f8cf3f3cf3f3
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 25086725277
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f1c3c7032f330c3100c3c0c3333c31
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f330f8cf3f3cf3f3
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 25084821357
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83f303c4030333030d
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 25084901357
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f3f3fbffe03fcc3e3fc433d03c40303330fcc33c7c3e
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 25084869437
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccf3efcf8c3e3f37fcd0cf83f3
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 25084949437
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3fffffe30f83fe3ff83f3
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 25084869457
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83f303c403033f3c0d
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 25084877457
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330ffc0d00c0cfc03c4c3e
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 25084917457
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0cc3f3f0fccff
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 25084933457
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83f303c403033f3c3d
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 25084941457
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c0cfc3ff03f1
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe3ff7ffd30f8ffe
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 25084949457
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0fcfc3df3f4ffc00c0cfc03c7ffd
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 25084957457
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff30f83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 25084805477
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0fffff83f333fcc3ef0f8ffc00c0cfc03c7cfe
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 25084805497
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcc3e0fccffc00c0cfc03c7c3f
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 25148981217
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccd03370cdf33400d33c7cf103c4030c0c0031c3c700d
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfc3e3008c3e0fcc0ff
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 25150581217
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f330f83f33fcfccdc034ccd03c4030f0c0031c3c4c32
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 25148989217
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbccdc00bc0d00c00f1c3c4ccd
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffff303ff3f333cfcf30fccff3
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 25150589217
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c803ec334ccdf334c0df0340f100c0c30c3c40cd
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3f33fcfff333cfcf330f80f3c3cc3f3
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 25148997217
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ef008c3e3f34ccdf337fcdf3c70f133c4c3100c303003c7c0d
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0fcff3ffcc3f333cfcf3cfcc0ff
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 25150597217
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf337c3203c70f100c3c3030c7c0d
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffcf03f03ff3f333cfcf30fccff3
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 25148853257
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83f303c40300c30ccd
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 25148853457
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f3f3fbffe03fcc3e3334fcd33c40300cf00f13fc7c3e
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 25149021217
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd33c4ff10c373f000c733000c3030c3c00f1
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fcc0ff33fff3ef3fbc3e3c08c3e3cfbffe
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 25150621217
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e0fccf323f34c3230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 25149061217
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff008c3ef0f8cff
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 25150661217
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303ffcfdf0c8c3e03c7c3d00c3c30f0c4cfd
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 25148909217
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0fffff83f333fcc3ef0f8cfd00c00f13ff7cfe
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 25148917217
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcc3e0fcccfd00c00f13ff7c3f
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 25148933397
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfd3ff4cf100c03cc03c4ff1
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f3f3fbffe0ccc0ff
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 25534565277
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ff33cc3fecff83f330f83f2c0f8fcc00c0ccc03c70fe
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 25534565477
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03ffffe0fcccfff0f83f230f8ffc00c0cfc03c7cfe
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part182
