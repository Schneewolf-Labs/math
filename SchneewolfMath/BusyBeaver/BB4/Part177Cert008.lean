import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c1132M : Machine 4 := unpackMachine4 20523437337
noncomputable def c1132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cf3c3ff00033f3000c3c300cc00f0
noncomputable def c1132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c40cc0c30f0cfc30ccc
noncomputable def c1132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1132tll c1132tlr
noncomputable def c1132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f334fcdff37f32
noncomputable def c1132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffefcf8cfef3fbffe
noncomputable def c1132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1132trl c1132trr
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132tll_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tll.values = true := by
  decide +kernel
theorem c1132tlr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tlr.values = true := by
  decide +kernel
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1132tll c1132tlr (by decide +kernel) c1132tll_closed c1132tlr_closed
theorem c1132trl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132trl.values = true := by
  decide +kernel
theorem c1132trr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132trr.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1132trl c1132trr (by decide +kernel) c1132trl_closed c1132trr_closed
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 20523437437
noncomputable def c1133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc7cfcfcf00fc33f3ffc
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1133tll c1133tlr
noncomputable def c1133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf323f37fcdf0cbcf2
noncomputable def c1133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffefcf8cfef3fbffe
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tll.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlr.values = true := by
  decide +kernel
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trl.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trr.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 20523437457
noncomputable def c1134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c1134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1134tll c1134tlr
noncomputable def c1134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c1134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c1134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1134trl c1134trr
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1134t⟩
theorem c1134tll_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tll.values = true := by
  decide +kernel
theorem c1134tlr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tlr.values = true := by
  decide +kernel
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1134tll c1134tlr (by decide +kernel) c1134tll_closed c1134tlr_closed
theorem c1134trl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trl.values = true := by
  decide +kernel
theorem c1134trr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trr.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1134trl c1134trr (by decide +kernel) c1134trl_closed c1134trr_closed
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 20523437477
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343f13337ffc33f3cfc03c7f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefff8f3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 20523437497
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcf0320c0f800f1000c3f030033f0f0cd
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 20523437537
noncomputable def c1137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0fc3ff0f0f00f000c3c30fcc3cf0
noncomputable def c1137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffc33f3cfc0ff3ffc
noncomputable def c1137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1137tll c1137tlr
noncomputable def c1137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf323f37fcdf0cbcf2
noncomputable def c1137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffefcf8cfef3fbffe
noncomputable def c1137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1137trl c1137trr
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137tll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tll.values = true := by
  decide +kernel
theorem c1137tlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlr.values = true := by
  decide +kernel
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1137tll c1137tlr (by decide +kernel) c1137tll_closed c1137tlr_closed
theorem c1137trl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trl.values = true := by
  decide +kernel
theorem c1137trr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trr.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1137trl c1137trr (by decide +kernel) c1137trl_closed c1137trr_closed
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 20523437577
noncomputable def c1138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f0ffcfff03f1
noncomputable def c1138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1138tll c1138tlr
noncomputable def c1138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f83f2f0cbf32f3cbff2
noncomputable def c1138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe33fbcfe0ffbffe
noncomputable def c1138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1138trl c1138trr
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138tll_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tll.values = true := by
  decide +kernel
theorem c1138tlr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tlr.values = true := by
  decide +kernel
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1138tll c1138tlr (by decide +kernel) c1138tll_closed c1138tlr_closed
theorem c1138trl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138trl.values = true := by
  decide +kernel
theorem c1138trr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138trr.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1138trl c1138trr (by decide +kernel) c1138trl_closed c1138trr_closed
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 22187437217
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0cdff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f0c0f83c3e00c0cfc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 22315437217
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030ccfcf032030c8303e003c4f0cd000c3f0300ccc00ccd
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 22379437217
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd3f33400f1fcfc3fff03c337ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f0000c0c0300c0cff320c0f8fc323ff34f0323ccc83c3e
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 22507437217
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc033303cccf03200f340fcd0c0f8f0cd0ffc000f10f3c00030fc0c030f00cfc00ccd
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 23019437217
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc333f00ccc0cf300fcc0ccd3c0c800f1000c3f0303c334303e
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 23083437237
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc3cf00fc3ff003c3330fcc3c3000c30300cc30f0
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf1ff303cccf300f1c333f0c033330cf03030c3c33ccc
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203cbc32fccb0f23f34ccdf334ff10fc73f1ffc7fcd
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfcffefffb33f33f80fec3f8f3e30fbc3efcfbcfe
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 23083437257
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1f03c7f30cf00c400f1fc030330c000c0f030fc0c0f30c
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cbf0f2033c83cf2cc0c8f032cc334f0cdfc334f0f2
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fbf33e033f8ccfe0ccfb333eff3c8303ecc0f8f33e
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc333fcccfcf33f00cfcc33fcf3f8fcfeff3fbc33f
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 23083437337
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337fccfc33ccc03c7c0c0030c0cf3c0030f0c3f30ffc0f0c
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f33fbf3e03fbcfef0fbff230f80f2f0cbf32f3c8f3e
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 23083437357
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc333f003f8303e0ccf80cfe3c0c8f00d3c337f00c000c3f030003c4f0f2
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 23083437377
noncomputable def c1148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c1148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff34ccdf333fcc03c7ccd
noncomputable def c1148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1148tll c1148tlr
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccfefcf80fef3fbc3e00f8c3ef3c8f32fcc80f2ffc8f3e
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1148t⟩
theorem c1148tll_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tll.values = true := by
  decide +kernel
theorem c1148tlr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tlr.values = true := by
  decide +kernel
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1148tll c1148tlr (by decide +kernel) c1148tll_closed c1148tlr_closed
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 23083437397
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff34ccdf333fcc03c7ccd
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1149tll c1149tlr
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff3f803ff0fc0fe3cfbf3e30f80f2f3cbff2f0f8cfe
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 23083437437
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00f1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f33fbf3e03fbcfef0fbff230f80f2f0cbf32f3c8f3e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 23083437457
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1151tll c1151tlr
noncomputable def c1151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0f80f2ff37c32fccbcf2
noncomputable def c1151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe03f8cfef3f8c3f
noncomputable def c1151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1151trl c1151trr
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151trl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trl.values = true := by
  decide +kernel
theorem c1151trr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trr.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1151trl c1151trr (by decide +kernel) c1151trl_closed c1151trr_closed
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 23083437477
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340f1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33fbffe3cf8c3ef0fbcf2fcc80f2ffcbf3e
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 23083437537
noncomputable def c1153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c1153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00f10fc43fc03f0cfcf3f0ffc
noncomputable def c1153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1153tll c1153tlr
noncomputable def c1153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbf323f37fcdf0c80f2
noncomputable def c1153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfefcf80fe33f8ffe
noncomputable def c1153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1153trl c1153trr
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1153t⟩
theorem c1153tll_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tll.values = true := by
  decide +kernel
theorem c1153tlr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tlr.values = true := by
  decide +kernel
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1153tll c1153tlr (by decide +kernel) c1153tll_closed c1153tlr_closed
theorem c1153trl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trl.values = true := by
  decide +kernel
theorem c1153trr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trr.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1153trl c1153trr (by decide +kernel) c1153trl_closed c1153trr_closed
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 23083437557
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfe0ccfcf0f20c0f8333e003c4f0cd000c3f030fc0f0f032
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 23083437577
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340f1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefffbf3ef0f8f3effcbf3203cbcf230f80fe
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 23083437597
noncomputable def c1156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbfcdf0cbf323337ccd3ff3ffc03c4fcd
noncomputable def c1156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1156tll c1156tlr
noncomputable def c1156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfef0f8f3e0fcbff230fbf3e
noncomputable def c1156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fffff833f3cfccff
noncomputable def c1156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1156trl c1156trr
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156tll_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tll.values = true := by
  decide +kernel
theorem c1156tlr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tlr.values = true := by
  decide +kernel
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1156tll c1156tlr (by decide +kernel) c1156tll_closed c1156tlr_closed
theorem c1156trl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156trl.values = true := by
  decide +kernel
theorem c1156trr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156trr.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1156trl c1156trr (by decide +kernel) c1156trl_closed c1156trr_closed
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 24875437217
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd0ffc000f13c3343f30000c3f0300ccc033f0
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff03c0c03c30ccfc303e3c0c80c3203cc80303
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 25131437217
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33430cd3c334330d003c4300d0f0343f0d
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8ff320c0f8fc323cf34ffcd3c0c8f332
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f0fcfc0c3f033cc03f3000fc033f
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 7723453397
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03cf0320c0f8000ffc03000f1000c3f0300c030f0fd
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 7723453597
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c7f33c003c7f03c000c3f03000cc0333c
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0cf0333c303e3c0c8f0f23f3c8333e
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 20523453597
noncomputable def c1161tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32dc8131ab42af31adead0002deb7aac000a04c6ab0002c6b7aac2af204c6ad00005eaf1802ae600012332d3800018000000000600ab3800018000011abc6032d9800048c
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb1abd638002deaf58e01560000e09b968000382000a0001638055800399d5e5a000e67400000032812af37adead32dcdeb7ab40001578ca05b96800399d
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495238007476) c1161tll c1161tlr
noncomputable def c1161trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e5a98d7379b96a635cdecb731addb58abcdeb76d6cb737addb58abc81316d6cb7204c5b597968009cc6015698d72f8055d6f5cbe6e5a0027318abcc6b76d6
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e5b5bd6f9db96d6f5be75e5a98d6f9db96a635be701575bd6f9d79680098cf6e5a002633c00056f57976e5b5bd737800026357970156002633c055a635be7
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1621038685406) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495163856550) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5eb78d6f5bd531a8131bd5f1abc0048000), (unpackWindows 7 3 5 0x196e4abcb72d5e5a02ac0028000), c1161t⟩
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tll.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495238007476) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trl.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1621038685406) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495163856550) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 6187477217
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd3fc43f1cfc7ff103c4cf0f3c00f000c3c30c3c30f1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03c033c0cfc0f33f8c3ef0fbffdcff4ffdf0cbcfe
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 11947477217
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e000c00f33f7cfd00c3c3003c7c32
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 12587477217
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33f8c3ef0f8033f3f43f133f40f000c3c3003c7c32
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 20523477297
noncomputable def c1165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3fc3ff03333cf000c3c3033c03f0
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff43f13f33fcc03c4cfd
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1165tll c1165tlr
noncomputable def c1165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff8cfef0c8c3ef0fbcfe
noncomputable def c1165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1165t⟩
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tll.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tlr.values = true := by
  decide +kernel
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165trl.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165trr.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 24491477217
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f43fdf0c80fd00c3c3003c4cfd
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 24555477217
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c3ef0f80fe33f7cfd00c3c3003c7c32
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0fc3f0ff8ffefff8cff
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 24875477217
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd0ff4ff000c3c3033c00f1
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30f83c3f0ffcff
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 25131477217
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcfff0cbcfd3ff40f100c3c3033f4c3e
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 25195477217
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c8c3ef0f8cfd00c3c3003c7cfd
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffe0fcccff
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 25387477217
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcfdf0c8c3e03c43f100c3c300fc0cfd
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ff3f8ffefff8cff
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 25451477217
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3230fbc3e0fc4cfd00c3c3003c7cfd
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffe0fcccff
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 2603493297
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1ff300f1c3c43cccf300f000c3c30c3c0fcc
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fc3e33fbcfef3f7c32ffc403d33f4c3e
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 3883493297
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc3e033fc32f3f4c3200fb0f1ff300f1cf30030f0c03cc3f30cfd
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 10283493297
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd03c4fccff303f1ffc03f03fc0cf000c3c30f3c03cc
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cffffbcfe3ff80cff0fbf3230f8332fff7c323cc8cfe
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 15403493297
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cf30fccff330cc00c3c3003303cc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30f803f03ffcfdc3c4c3d33f7c32
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 16683493297
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff0c8cfdf3f4c3e03c4fccff303cc00c3c30cf330f1
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 20523493297
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff43f1ff300f133f7ff00f303f000c3c303fc0fcc
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fffff80ffc3fccfef3f8c3efff7c32f0f8ffe
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 21803493297
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc4fcc00c3c300f33fcc
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffcfe03ffc3ef3f7c3230f8cfe
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1323493397
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc4f0fd0ffc400f103fc4fff13cf33c3f00cf3003f0000c3f03030fc3f3cc
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c0f0f3cffbf3fe0fc3cf0fefc3f8303e3c0cbf032fc0f833fe
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 2603493397
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f7f0fd30fc403f1c0fc7c3f1003c4f3ccfcf3033cc000c3f030ccf3300f1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c3f0f33c3fcf0fcfc3f30fe03c3cf03efc0c8303e0c3fb0f0f
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 3883493397
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf33f3cc0cf3030cccc33333ccf0fc303f030fc3f030000c0303000fc0300c
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f40032c03f7fff1003f4f0fdcffc7cff10ffc70ff1c03c40ff133fc4fff1
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1182tll c1182tlr
noncomputable def c1182trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff8f3fefc3fbf03e3c3f833fef0fcb03f230fcb00f2fc0c800f200fc8303e
noncomputable def c1182trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3fff0f0fc3ccf0ff3c3f3f0f03c3cc30ff0c3c030f0003f000fc0c3f0f0f
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trl.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trr.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 7723493397
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccfcfc3fff00cf33fc30000c3f030030c3ff30
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3fcc8303e0f0f8f0323c3f4fcfd3fff4fc32
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 10283493397
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4c93432cb4151324d0000d0544c93400cb415136e10d52cb404db84b2cb2d0136e154b2cb404db84b54b2d0136e10032cb400001cb5587ce136e10000cb400001400d560900000000003001491c00000c00000061f543000001c35587ce136e10cb2cb40
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x94db0032d585005240003547400005587d51d000000003140452532cb5586c0001552d561b000007d50c50115b8552d52d8056e10cb54b6015b84b2d52d81324d2d52d0544c93552cb4151324d0d52d05415b8400d52d8052530cb5586c
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 336782020497492) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x94db2cb4215a2536c00d0856894db0cb4215a00015561c6c9852530d059b261494cb4166c9801495587d356000140000243801490000070200001560e1c08015b0d52d5852536cb2cb561494db54b2d5850056cb54b5614000561f5490e
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1492d561c4f25324b2d058dc94c954b416372532400d058dc00000d560e1700000b558385c94c90cb416371494c355825f8015b0d5621720056cb55885c894c92cb54d622532400d5358894c90cb54d622532552d5358852532d56097e
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 163669739839834) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 163668531795333) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x5587cb5580d56187d554b54b2d50cb5400d554b40b2d00cb4000d02d52c354b54b2cb2cb0cb2c00cb0000c0000), (unpackWindows 7 3 6 0x94db0056c5253253240149000140000), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 336782020497492) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 163669739839834) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 163668531795333) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 14123493397
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a5f75de491e97dd779247a5f15de490002c5779242a5f15de490002dd779242a5e01c64900005d77180000a01c6491e93800018000000000600a938000180000115dc601e978071924
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f4800389d000038aeed40002ee32817a6b75dd72000000032810152000e275e9ac5775c8001b75dd720006c5775c82a6a01c5721e9a80715c82a6b15dd720a9add775c8
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1745294792) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e9780714ae2a5f15dd2b8002dd7748e7a5e0001238002c57748e2a5e01c52b805480003824bd20000e08054aeebbd5015238aef552f48e2bbd54bd2bbaef54002800048e
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54aef2abf4bd2bbcaafc0548e32abf000038c9a5c0002ef26974bd238caafd2f48e2b7de0152bbadf792f480037c62a5f75dd2b9e97dd774ae015238adf792f4aeeb7de
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102325114030) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49200053) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x175de2bb80715dd638ac0018000), (unpackWindows 6 3 5 0x1e97952f4bd202a40028000), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1745294792) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102325114030) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49200053) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 15403493397
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f433f13cfc7f3f13cf33f3cc000c3f0300cf3000f1
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3ffc0f8f0fe3c0cbf0320c0fbf0fe
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 16683493397
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c8f0f2fc3f400f13c3f4f0323cf33f0cc0cf33f00c000c3f0303c333f3cc
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3ccfff33f0fcfcf03ffc0fff3f20cfc8f3f20c0f8333f
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 23083493397
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3000f10f0303f0c0cf33f3f0fffc3fc30000c3f030ffcc0300c
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc0f3f0c0f83c3e000fcff32003c8f0323f3f4fffd3f0c80cf2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 2603493497
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0f70fd03c4ffcfff03f1ffc03f03fc0cf000c3c30f3c03fc
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffffbcfe3ff8ccff0fbc3230f8ffd0ff73fdfff4cfe
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 3883493497
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc3e333fc32f3f4c32c0fb0f1fff00f1cff0030f0c03fc3ff0cfd
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 9003493497
noncomputable def c1191tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1523bceaf0002de0baa4000a01cea900000e0b69400000000600a9380001800001082c600000420b694
noncomputable def c1191tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bf30bc2f012fcde10bc04bf23bc2f012fc8e10bc001537bceaf12fc8003bc04bf201c2f012fcc210bc0
noncomputable def c1191tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22753000124) c1191tlll c1191tllr
noncomputable def c1191tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca052fcc2f7bc04bf37bdef012fcde17bc04bf201def012fc8e17bc04bf3085ef012fc8ef7bc0
noncomputable def c1191tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1537bc17540548ef05d501530bc175400280705d50152000e6740000e105b5000108416d4002de105d5
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68563585) c1191tlrl c1191tlrr
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304830086080) c1191tll c1191tlr
noncomputable def c1191trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001238a97def79e501520000e08a978ef79e52a5e385e794a97c2179e52a5f785e794a97c2f79e5
noncomputable def c1191trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a5e3bc3308a97c210cc22a5f7843308a978070cc201523841eb8054c2107ae01537841eb8a978e10cc2
noncomputable def c1191trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740340878) c1191trll c1191trlr
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a6b7bde13ca9a8ef784f2a6b0bde13ca9ac21784f2a6a01de13ca9a8e1784f2a6b785e13c05adef082f016a3bc20bc05ac2f082f001b08420bca97def0cc2001a01c20bc0068e1082f001b78420bc05a800384f
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727932931266) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727863228901) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5ef785ee3bdef0bc2171c2e01def7842f01de178421080e1000e1082c0018000), (unpackWindows 4 3 5 0x2a5e02a40028000), c1191t⟩
theorem c1191tlll_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlll.values = true := by
  decide +kernel
theorem c1191tllr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tllr.values = true := by
  decide +kernel
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22753000124) c1191tlll c1191tllr (by decide +kernel) c1191tlll_closed c1191tllr_closed
theorem c1191tlrl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlrl.values = true := by
  decide +kernel
theorem c1191tlrr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlrr.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68563585) c1191tlrl c1191tlrr (by decide +kernel) c1191tlrl_closed c1191tlrr_closed
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304830086080) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trll_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trll.values = true := by
  decide +kernel
theorem c1191trlr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trlr.values = true := by
  decide +kernel
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740340878) c1191trll c1191trlr (by decide +kernel) c1191trll_closed c1191trlr_closed
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727932931266) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727863228901) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 15403493497
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c3c3033f03fc
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 16683493497
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ef3f7c32f0fbffc03c43fc00c3c303ff0cfd
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 20523493497
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f7c3230fbffc03c43fc00c3c303ff0cfd
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 21803493497
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f4ffcfff03f000c3c300ff00f1
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe33ffcff33fbcfef0c8c3ef0f8ffe
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 23083493497
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4ffc00c3c300ff3ffc
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0f8cfef3f8ffe
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 2603493597
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a5e38af360a97e6abcd8000038af2c000066abcb02a5e38af3612f780719a4000abcd6691e93800018000000000600a938000180000a01c66912f7af359a4
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4bec01c57340062f355cd015355e6af5ef4d579abd001801c5735ef4800389d015315e6af400055792810000000ca0400045792810152000e275ef4c579abd
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102359932120) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a5f15e5f59e97c5797d67bd2bcd5eb8a9780037c67a5e000df1805480717ae7bd201c5eb8002800048e01520000e09ef480003824bde0001238054af357ae
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa97e6b3b3f7a5f9acecfc00066b36172a5e38cecfde978e33b3f000b9aad3992f7e6ab4e67a5f55e5f580028e2b4e64bde38ad3980000e33617
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727952365526) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304377382349) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaf315e579a8071cd5638ac0018000), (unpackWindows 7 3 5 0x97bde97952f7bd202a40028000), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102359932120) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727952365526) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304377382349) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 3883493597
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f8f03e3c0c8f0fdfc3f7f032003c4f3fcfcff033fc000c3f030ccff300f1
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf33f3fcfcfcff3fc3fe03f3f03fecc3f803fe30ffb0fcf
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 7723493597
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1fcff3fffcff3f3ff3cfc3f033fcfccf3f03c0ccf00330000c3f03003cc03f3c
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3cf3c0fcf0333c3f3e3c33cfccf0c0f8f3f23ffc8f0f23c3f4f0323f3c8333e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 9003493597
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x152000e6740004d74695000195d1a540004eee2810000000ca0400051a328100019bb8a0405d80735dc4c7601cd6b131dae995ac000a01cee9000000001802a4e00006000002e8d180000aba66e9005dae995dc
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a634cae9bca988e6ba6f000b4cae9bc00053377172a634caf7480000e77717000a39ae9bc002d337dba015395d22d80028e77dba000aba35238054e574cc501520000e08002800048e015335d22d8a988e6bdd2
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22764014789) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xba6699b8e77cae935d0039ae8da65639ac0018000), (unpackWindows 4 3 5 0x2a6202a40028000), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22764014789) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 10283493597
noncomputable def c1201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc3fff3f0fc0cff0f3fc03fc03ff0000c3f0300cfc0f0fc
noncomputable def c1201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f2fcfcbf03203cc833f2fc3f40ffd003c40ff13c3f4f032
noncomputable def c1201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1201tll c1201tlr
noncomputable def c1201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe0cff8ff3effcf8f0fefc0f80f3e3ffcbfff20c0f83f3e
noncomputable def c1201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcfffff833cffcff83ffe3fff8f3cf
noncomputable def c1201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1201trl c1201trr
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1201t⟩
theorem c1201tll_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tll.values = true := by
  decide +kernel
theorem c1201tlr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tlr.values = true := by
  decide +kernel
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1201tll c1201tlr (by decide +kernel) c1201tll_closed c1201tlr_closed
theorem c1201trl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201trl.values = true := by
  decide +kernel
theorem c1201trr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201trr.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1201trl c1201trr (by decide +kernel) c1201trl_closed c1201trr_closed
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 14123493597
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcf0320c0f800f1000c3f0300cff0f0fd
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 16683493597
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8f0fdfc3f4f0323cff3f3fc000c3f0300cff000f1
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cff8f3fefc0f8f0fefc3fbf3fe
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
