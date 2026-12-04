import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3268M : Machine 4 := unpackMachine4 24077573217
noncomputable def c3268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b03333083f10ff43f000c0cf003c4fc2
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3268t⟩
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  decide +kernel
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 24078053217
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f083f10cf43fd0fc0ff000c00f033c00f1
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3f3c0ff33fc0cf3333c38cce3f3b0f3
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 24078213217
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0ff4cc23f080f100c0cf00fc03f1
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0f33338fcec0cc3f3
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 24078373217
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08c0e0ff40c23308ff003c4cf000c00f00fc03f1
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff333c3cf0333338fce0ccf3f3
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 24079173217
noncomputable def c3272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0ff4cf23fc80f100c0cf00fc03f1
noncomputable def c3272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f3f3b033c0ff0ff
noncomputable def c3272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3272tl c3272tr
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3272t⟩
theorem c3272tl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tl.values = true := by
  decide +kernel
theorem c3272tr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tr.values = true := by
  decide +kernel
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3272tl c3272tr (by decide +kernel) c3272tl_closed c3272tr_closed
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 24079653217
noncomputable def c3273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b03333c83f10ff43f000c0cf003c4ff2
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3273t⟩
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  decide +kernel
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 24079813217
noncomputable def c3274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20ff4cf20fc80f100c0cf00fc03f1
noncomputable def c3274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03333383ce3f3b03f
noncomputable def c3274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3274tl c3274tr
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3274t⟩
theorem c3274tl_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tl.values = true := by
  decide +kernel
theorem c3274tr_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tr.values = true := by
  decide +kernel
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3274tl c3274tr (by decide +kernel) c3274tl_closed c3274tr_closed
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 24079973217
noncomputable def c3275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20ff4cf20fc80f100c0cf00fc03f1
noncomputable def c3275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fcec0cf03f
noncomputable def c3275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3275tl c3275tr
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3275t⟩
theorem c3275tl_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275tl.values = true := by
  decide +kernel
theorem c3275tr_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275tr.values = true := by
  decide +kernel
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3275tl c3275tr (by decide +kernel) c3275tl_closed c3275tr_closed
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 3596941217
noncomputable def c3276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc40ff10ffc73ff1003c4c0f1000c030f0cc3c3c0f1
noncomputable def c3276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cf3cefcf38c0330c03b300e00ff4c3fdf0ff433ce
noncomputable def c3276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c3276tl c3276tr
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3276t⟩
theorem c3276tl_closed : every (GhostNGram.checkLocal c3276M c3276S 2) c3276tl.values = true := by
  decide +kernel
theorem c3276tr_closed : every (GhostNGram.checkLocal c3276M c3276S 2) c3276tr.values = true := by
  decide +kernel
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 2) c3276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c3276tl c3276tr (by decide +kernel) c3276tl_closed c3276tr_closed
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 4877101217
noncomputable def c3277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x8ffdfff43fd3fc7ff1cff43f103c70f133c003003c30f0f3c33f1
noncomputable def c3277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03f033003c0cfff383ce3f38cce30380cef338033
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3277t⟩
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tl.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tr.values = true := by
  decide +kernel
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 4878381217
noncomputable def c3278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x8ffdfff43fd3fc7ff1cff43f103c70f133c003003c30f0f3c33f1
noncomputable def c3278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03f033003c0cfff383ce3f38cce30380cef338033
noncomputable def c3278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3278tl c3278tr
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3278t⟩
theorem c3278tl_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tl.values = true := by
  decide +kernel
theorem c3278tr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tr.values = true := by
  decide +kernel
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3278tl c3278tr (by decide +kernel) c3278tl_closed c3278tr_closed
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 4878701217
noncomputable def c3279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7cf003c70f000c0c3003c0cf0
noncomputable def c3279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40fdcfc4ff1ffc70fd
noncomputable def c3279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3279tll c3279tlr
noncomputable def c3279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f380ce00c800e3038cce
noncomputable def c3279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f00cf033003c0cf
noncomputable def c3279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3279trl c3279trr
noncomputable def c3279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3279tl c3279tr
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3279t⟩
theorem c3279tll_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tll.values = true := by
  decide +kernel
theorem c3279tlr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tlr.values = true := by
  decide +kernel
theorem c3279tl_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3279tll c3279tlr (by decide +kernel) c3279tll_closed c3279tlr_closed
theorem c3279trl_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279trl.values = true := by
  decide +kernel
theorem c3279trr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279trr.values = true := by
  decide +kernel
theorem c3279tr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3279trl c3279trr (by decide +kernel) c3279trl_closed c3279trr_closed
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3279tl c3279tr (by decide +kernel) c3279tl_closed c3279tr_closed
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 4879981217
noncomputable def c3280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c3280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4ff1c3c43f1cfc7ff1
noncomputable def c3280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3280tll c3280tlr
noncomputable def c3280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f38fceff38cce0038c0e033bcce
noncomputable def c3280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f03cf0f3003c0cf
noncomputable def c3280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3280trl c3280trr
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3280t⟩
theorem c3280tll_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tll.values = true := by
  decide +kernel
theorem c3280tlr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tlr.values = true := by
  decide +kernel
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3280tll c3280tlr (by decide +kernel) c3280tll_closed c3280tlr_closed
theorem c3280trl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280trl.values = true := by
  decide +kernel
theorem c3280trr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280trr.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3280trl c3280trr (by decide +kernel) c3280trl_closed c3280trr_closed
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 9999181217
noncomputable def c3281t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03cc0cf0cf38f0f20c038c0330c3f40ff13c0f43331000c030f0003c403fd
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3281t⟩
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 2) c3281t.values = true := by
  decide +kernel
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 11278381217
noncomputable def c3282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0008c023c080f10fc4cf000c00f03fc03fd
noncomputable def c3282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c00fc03f30fcccf0f33f38033c0cf3f3
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3282t⟩
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  decide +kernel
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 11279981217
noncomputable def c3283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c83323cc80f10fc43f000c0cf03fc03fd
noncomputable def c3283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f00fcc3c0cf03cf0f33f3b033cccf3f3
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3283t⟩
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  decide +kernel
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 16397101217
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f4c3d03f4ff10fc73f1ffc4cf103c70f1f3c0030c0c0cf030c7cf1
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ffff3bcce3f3b033f03bc023038ffd0ff73fdfff4cce
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 16398701217
noncomputable def c3285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fdffc73f13fc4c3dc3c4c3103c4cf000c3c30f3c03f1
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ccfceff3b03f333bc323038ffd0ff73fdfff7cce
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3285t⟩
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tl.values = true := by
  decide +kernel
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 17676941217
noncomputable def c3286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff73ff13ffc7fff1003c40ff1000c030f0cc3c03ff1
noncomputable def c3286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fffcf38c033303fc33cef0ff4300ecc038f3ce
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3286t⟩
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tl.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tr.values = true := by
  decide +kernel
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287 : VerifiedNonhalting4 := ⟨BB4Hard.M1, BB4Hard.m1_nonhalting⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 18956941377
noncomputable def c3288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd3ffc7fff10ffc400f103fc73ff10c330c3f0f0fc330f0000c030f000fc330cc
noncomputable def c3288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffcc0fcc0ff003ccc0333c0cf00f33cf3bc30e0cf38030ef0ff4300e30c3bf3ce
noncomputable def c3288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3288tl c3288tr
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3288t⟩
theorem c3288tl_closed : every (GhostNGram.checkLocal c3288M c3288S 2) c3288tl.values = true := by
  decide +kernel
theorem c3288tr_closed : every (GhostNGram.checkLocal c3288M c3288S 2) c3288tr.values = true := by
  decide +kernel
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 2) c3288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3288tl c3288tr (by decide +kernel) c3288tl_closed c3288tr_closed
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 18956941577
noncomputable def c3289tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff1003c700f103fc430fc000c030f0cc3c330fc
noncomputable def c3289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff403fdc0ff4fff1f3fc43ff1cffc7fff1
noncomputable def c3289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c3289tll c3289tlr
noncomputable def c3289trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf38c3ce0c03803cec0f3bc3ce
noncomputable def c3289trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303ff303f300ccf0330c0fc00ff
noncomputable def c3289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3289trl c3289trr
noncomputable def c3289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3289tl c3289tr
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3289t⟩
theorem c3289tll_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289tll.values = true := by
  decide +kernel
theorem c3289tlr_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289tlr.values = true := by
  decide +kernel
theorem c3289tl_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c3289tll c3289tlr (by decide +kernel) c3289tll_closed c3289tlr_closed
theorem c3289trl_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289trl.values = true := by
  decide +kernel
theorem c3289trr_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289trr.values = true := by
  decide +kernel
theorem c3289tr_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3289trl c3289trr (by decide +kernel) c3289trl_closed c3289trr_closed
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3289tl c3289tr (by decide +kernel) c3289tl_closed c3289tr_closed
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 24078381217
noncomputable def c3290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0308cc23f080f10fc4cf000c00f03fc03fd
noncomputable def c3290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcccf0f33f3b0330ccf3f3
noncomputable def c3290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3290tl c3290tr
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3290t⟩
theorem c3290tl_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tl.values = true := by
  decide +kernel
theorem c3290tr_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tr.values = true := by
  decide +kernel
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3290tl c3290tr (by decide +kernel) c3290tl_closed c3290tr_closed
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 24079981217
noncomputable def c3291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20ff4cf20fc80f100c0cf00fc03f1
noncomputable def c3291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fcec0cf03f
noncomputable def c3291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3291tl c3291tr
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291tl_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tl.values = true := by
  decide +kernel
theorem c3291tr_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tr.values = true := by
  decide +kernel
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3291tl c3291tr (by decide +kernel) c3291tl_closed c3291tr_closed
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 1037109237
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3fd0f08c0e03303cc00c0cf000300f1
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 1037109337
noncomputable def c3293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c383c2303b03303c40cc0f30cf000c03303fc03fd
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3293t⟩
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  decide +kernel
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 1037109577
noncomputable def c3294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff43c230383fc00c0cf003f00f1
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3294t⟩
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  decide +kernel
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 1037269217
noncomputable def c3295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3c230380fd00c0cf003c43fd
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3295t⟩
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  decide +kernel
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 1037909217
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333038f0ecccc0f10ff4cf000c03303fc03c2
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 1038069217
noncomputable def c3297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30833d0ff433100c0cf03fc00f1
noncomputable def c3297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e0f08fc2303b033
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3297t⟩
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tl.values = true := by
  decide +kernel
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tr.values = true := by
  decide +kernel
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 1038229217
noncomputable def c3298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b3330c083fd0008ff000c0cf003c43c2
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3298t⟩
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  decide +kernel
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 4878389217
noncomputable def c3299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c200fc403fdc00083cf0000c030f0033c000f1
noncomputable def c3299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f03ccccf333003c3ccec3f08300e0c338c033
noncomputable def c3299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c3299tl c3299tr
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3299t⟩
theorem c3299tl_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tl.values = true := by
  decide +kernel
theorem c3299tr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tr.values = true := by
  decide +kernel
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c3299tl c3299tr (by decide +kernel) c3299tl_closed c3299tr_closed
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 6158389217
noncomputable def c3300tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca061d50009de0c418002778005555f3de02dd40027782f750009de0000000006000003cc9180000a0026aa3b750009de0
noncomputable def c3300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9abcc0b10e813bba9000af9eeea5588013beb1bdee04eeea7b7b813bba9000004d5e5405b813bba92dee04eeea61db813bba9
noncomputable def c3300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26358401) c3300tll c3300tlr
noncomputable def c3300trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeab0000120c05bd5f356e0154000120eeac0000483edee00255ba1db800956e000af325438b7b800956ebdee00255bb10e800956e
noncomputable def c3300trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5620002595c05555e6c27bab004d60fcb7526afc4fedd4000309e1d50000c270001579920caac26af99bbdd4000309f1060000c27
noncomputable def c3300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253784089731) c3300trl c3300trr
noncomputable def c3300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3300tl c3300tr
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4d6af9a6af79920026af30000), (unpackWindows 16 3 5 0xc43b75621dbf6f7bdee5bdc05bab10c4190eabb755eea2dd402a80028000), c3300t⟩
theorem c3300tll_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tll.values = true := by
  decide +kernel
theorem c3300tlr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tlr.values = true := by
  decide +kernel
theorem c3300tl_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26358401) c3300tll c3300tlr (by decide +kernel) c3300tll_closed c3300tlr_closed
theorem c3300trl_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300trl.values = true := by
  decide +kernel
theorem c3300trr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300trr.values = true := by
  decide +kernel
theorem c3300tr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253784089731) c3300trl c3300trr (by decide +kernel) c3300trl_closed c3300trr_closed
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3300tl c3300tr (by decide +kernel) c3300tl_closed c3300tr_closed
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 8718389217
noncomputable def c3301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf08c0e0fc40fd0ff4cf03fc0f3000c0c3003c00f1
noncomputable def c3301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f0ccf3333338fcec0cf0f3
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3301t⟩
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tl.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tr.values = true := by
  decide +kernel
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 9998389217
noncomputable def c3302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c2030bcc2f00803d0ff7f0203c4c313cc4cf000c00f03fc03f1
noncomputable def c3302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf3c3f0cf303f3f3c03f30fcccf0330ccccce3038f0e3f3b0f3
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3302t⟩
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  decide +kernel
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 11278389217
noncomputable def c3303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38f020008c020f080f10fc4cf000c00f03fc03fd
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf003f00fcc3f333c3cf0333f380330ccf3f3
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3303t⟩
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tl.values = true := by
  decide +kernel
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 15118389217
noncomputable def c3304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f403fdcffc000f100fc433f0ccfc030f0000c33030033c03ff0
noncomputable def c3304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccf3f300cc0f33300fc300e0c3380fc233ff433c20ff083cce
noncomputable def c3304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3304tl c3304tr
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3304t⟩
theorem c3304tl_closed : every (GhostNGram.checkLocal c3304M c3304S 2) c3304tl.values = true := by
  decide +kernel
theorem c3304tr_closed : every (GhostNGram.checkLocal c3304M c3304S 2) c3304tr.values = true := by
  decide +kernel
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 2) c3304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3304tl c3304tr (by decide +kernel) c3304tl_closed c3304tr_closed
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 16398389217
noncomputable def c3305tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf54a0000c0a31b80003022aba9cbee66b188000b99f5620002e66f268000da5000004e5e5400000032810000648ca040028009ca8000000006000003cc918097aa0000a063188000b99
noncomputable def c3305tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xede40025b9ef2f0000aefac62001a37c05565e6ea78c62001a37fd5880068df0001979920d5db813993e0154000120c002bcc950e00009cbcc08002800050eede4006fcda5ea8006897
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962319475458) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9ca72f799200272f30000), (unpackWindows 11 3 5 0x17978aaeabb797abdbcbd58d6318c6202a80028000), c3305t⟩
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 2) c3305tl.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 2) c3305tr.values = true := by
  decide +kernel
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 2) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962319475458) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 17678389217
noncomputable def c3306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0803fdcc00800f1000c030f0033c003f1
noncomputable def c3306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfc0f33300fc3ccecff08300e0c338c033
noncomputable def c3306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c3306tl c3306tr
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3306t⟩
theorem c3306tl_closed : every (GhostNGram.checkLocal c3306M c3306S 2) c3306tl.values = true := by
  decide +kernel
theorem c3306tr_closed : every (GhostNGram.checkLocal c3306M c3306S 2) c3306tr.values = true := by
  decide +kernel
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 2) c3306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c3306tl c3306tr (by decide +kernel) c3306tl_closed c3306tr_closed
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 21518389217
noncomputable def c3307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c383fd0f08c0e3fc00f100c00f033c03f1
noncomputable def c3307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f33f3b0330ccf3f3
noncomputable def c3307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3307tl c3307tr
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3307t⟩
theorem c3307tl_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tl.values = true := by
  decide +kernel
theorem c3307tr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tr.values = true := by
  decide +kernel
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3307tl c3307tr (by decide +kernel) c3307tl_closed c3307tr_closed
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 22798389217
noncomputable def c3308tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1ffc00f133c7cf000c00f033c0ff0
noncomputable def c3308tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0383c23038ffd3fc7ff10ff7ffd
noncomputable def c3308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3308tll c3308tlr
noncomputable def c3308trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffcec0cc3cefc38ccef338fce
noncomputable def c3308trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fc3cf3f3c0fc0ff
noncomputable def c3308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c3308trl c3308trr
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3308t⟩
theorem c3308tll_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tll.values = true := by
  decide +kernel
theorem c3308tlr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tlr.values = true := by
  decide +kernel
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3308tll c3308tlr (by decide +kernel) c3308tll_closed c3308tlr_closed
theorem c3308trl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308trl.values = true := by
  decide +kernel
theorem c3308trr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308trr.values = true := by
  decide +kernel
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c3308trl c3308trr (by decide +kernel) c3308trl_closed c3308trr_closed
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 24078389217
noncomputable def c3309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08c0e0308cc20f080f10fc4cf000c00f03fc03fd
noncomputable def c3309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff333c3cf0333338fce0ccf3f3
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3309t⟩
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tl.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tr.values = true := by
  decide +kernel
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 1038709237
noncomputable def c3310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100ff7f3ccccf30f3cc003c4c0ccf033330f0000c030f0c003033cc
noncomputable def c3310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038c033cffc8fff2fffc8cff2f3fc80ff230ff7c3fdc3fc83ff2
noncomputable def c3310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c3310tl c3310tr
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3310t⟩
theorem c3310tl_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310tl.values = true := by
  decide +kernel
theorem c3310tr_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310tr.values = true := by
  decide +kernel
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c3310tl c3310tr (by decide +kernel) c3310tl_closed c3310tr_closed
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 1038709337
noncomputable def c3311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c383f2303b03303c4ccc3f30ff000c0cf00c303fd
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3311t⟩
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  decide +kernel
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 1038709357
noncomputable def c3312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3330fcc03c4c0c00c0cf03fc0f0c
noncomputable def c3312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccc0e0ff40f20fc8f0e
noncomputable def c3312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3312tl c3312tr
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3312t⟩
theorem c3312tl_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312tl.values = true := by
  decide +kernel
theorem c3312tr_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312tr.values = true := by
  decide +kernel
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3312tl c3312tr (by decide +kernel) c3312tl_closed c3312tr_closed
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 1038709557
noncomputable def c3313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff43f23038ffc00c0cf033f00f1
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3313t⟩
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  decide +kernel
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 9999189217
noncomputable def c3314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cf43fd03c80f100c0cf03fc003d
noncomputable def c3314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333f0f33c3b033cccf3f3
noncomputable def c3314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3314tl c3314tr
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3314t⟩
theorem c3314tl_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314tl.values = true := by
  decide +kernel
theorem c3314tr_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314tr.values = true := by
  decide +kernel
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3314tl c3314tr (by decide +kernel) c3314tl_closed c3314tr_closed
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 3599509217
noncomputable def c3315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff40ffdc00f700fd00ff43ff0003c433f0000c030f003fc00ff1
noncomputable def c3315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3fce300ccc0cf33fc8300e303c8c3f203fc833ce
noncomputable def c3315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c3315tl c3315tr
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3315t⟩
theorem c3315tl_closed : every (GhostNGram.checkLocal c3315M c3315S 2) c3315tl.values = true := by
  decide +kernel
theorem c3315tr_closed : every (GhostNGram.checkLocal c3315M c3315S 2) c3315tr.values = true := by
  decide +kernel
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 2) c3315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c3315tl c3315tr (by decide +kernel) c3315tl_closed c3315tr_closed
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 4879509217
noncomputable def c3316tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbaa40000e0a50f80fdba954a004d7ec7f7b80fdba9000004d5e56f7b80fdba987ee03f6ea4000000328194180026b821f50007ee8bdd4001fb2000000001800001579c6000028009aa8fdd4001fb200003ce3281
noncomputable def c3316tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x54a0002595c05526af91f87d4000349ef75000091f0154000120e0cc0000483fdd4000247ff7b8007576943e002555af7b80075769418000309800026af382000a0001438002d5e750e2aa404d60fa1fb8007576
noncomputable def c3316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4307046892418) c3316tl c3316tr
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6af0013579c0038000), (unpackWindows 13 3 5 0x4a1f87effbdef7b955254a128321f57eeabdd402a80028000), c3316t⟩
theorem c3316tl_closed : every (GhostNGram.checkLocal c3316M c3316S 2) c3316tl.values = true := by
  decide +kernel
theorem c3316tr_closed : every (GhostNGram.checkLocal c3316M c3316S 2) c3316tr.values = true := by
  decide +kernel
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 2) c3316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4307046892418) c3316tl c3316tr (by decide +kernel) c3316tl_closed c3316tr_closed
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 6159509217
noncomputable def c3317tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9abce0a50e813bba954a004efac7b7b813bba9000004d5e56f7b813bba9876e04eeea40000003281875400277825060009de0bdd4002778000000001800001579c6000028009aa8edd400277800003ce3281
noncomputable def c3317tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x54a0002595e5060000c272aa404d60ffb750000c2701549abe47ef750000c278754000309faac00004830154000120eeac0000483876e00255b8002d5e750ebdee00255bbb7b800956e943a00255ba0cc0000483
noncomputable def c3317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3317tl c3317tr
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5e0026af38000), (unpackWindows 13 3 5 0x4a1d876fdbdef7b955254a128321d576eabdd402a80028000), c3317t⟩
theorem c3317tl_closed : every (GhostNGram.checkLocal c3317M c3317S 2) c3317tl.values = true := by
  decide +kernel
theorem c3317tr_closed : every (GhostNGram.checkLocal c3317M c3317S 2) c3317tr.values = true := by
  decide +kernel
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 2) c3317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3317tl c3317tr (by decide +kernel) c3317tl_closed c3317tr_closed
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 8719509217
noncomputable def c3318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0fc80f10fc40fd33c03f000c0c303cc0ff0
noncomputable def c3318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333c38cce3f3b0f3
noncomputable def c3318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3318tl c3318tr
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3318t⟩
theorem c3318tl_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tl.values = true := by
  decide +kernel
theorem c3318tr_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tr.values = true := by
  decide +kernel
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3318tl c3318tr (by decide +kernel) c3318tl_closed c3318tr_closed
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 21519509217
noncomputable def c3319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b0330ff40f10fc43f000c0cf03fc03f2
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3319t⟩
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  decide +kernel
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 22799509217
noncomputable def c3320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7ff10fc4ff10ff40f133c7cf000c0cf00fc3cf1
noncomputable def c3320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0cf03fc3fc3ce3f38cce303bc0ef33bfce
noncomputable def c3320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3320tl c3320tr
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3320t⟩
theorem c3320tl_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tl.values = true := by
  decide +kernel
theorem c3320tr_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tr.values = true := by
  decide +kernel
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3320tl c3320tr (by decide +kernel) c3320tl_closed c3320tr_closed
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 1039829217
noncomputable def c3321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330fc8c0e03c403033c03fd
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3321t⟩
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  decide +kernel
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 4879989217
noncomputable def c3322tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x312d80fdaa8000adbf6aa36ad80fdaa82ab603f6aa20ad80fdaa874b603f6aa1d2800fdaa8c4a003f6aa000036fd1800000000060000034e9180000a0026aa000d80fdaa8
noncomputable def c3322tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1cdbf6b20aa736fdac82ab00026b220ac0009ac8dab00026b236adb6fdaa874b6dbf6aa0aadb6fdaa8c4a0dbf6aa000db6fdaa882b6dbf6aa312db6fdaa8
noncomputable def c3322tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003659905704) c3322tllll c3322tlllr
noncomputable def c3322tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17ed5a540005fb5db90000748ca040005fa3281000004d5a560ac36fdac8dab0dbf6b2312736fdac8da9cdbf6b21d2736fdac82ab0dbf6b200000003281
noncomputable def c3322tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93a47ed77055891fb5dc156257ed76e40e91fb5dc153a47ed77040e95fb5db953a57ed76e55b55fb5db994157ed76e41b55fb5db996d57ed76e64e95fb5db9
noncomputable def c3322tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22917373369) c3322tllrl c3322tllrr
noncomputable def c3322tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243909638856) c3322tlll c3322tllr
noncomputable def c3322tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d57ed77855b55fb5de196d404d77840555fb5de194157ed77865050135de106d404d77855895fb5dc153a57ed77064e95fb5dc1015404d77855b50135de1
noncomputable def c3322tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17ed5bb40555fb56ed53a47ed5bb64e91fb56ed56247ed5bb55b51fb56ed96d47ed5bb65051fb56ed00007ed5bb40551fb56ed06d47ed5bb40e91fb56ed
noncomputable def c3322tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2591307816417) c3322tlrll c3322tlrlr
noncomputable def c3322tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1dab4e08002800050e82b00000e0b6ac000038200009ab4e094e95fb56ed93a57ed5bb65b55fb56ed06d57ed5bb55b55fb56ed03a57ed5bb55895fb56ed
noncomputable def c3322tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82b7dab6eab6adf6adbaac4a1dab6ea800df6adbaa2ab7dab6ea8aac76ad91e000bdab6eab6ac000091e000adbf543a0ac000091e2ab09ab6479d2876adbaa
noncomputable def c3322tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726570254) c3322tlrrl c3322tlrrr
noncomputable def c3322tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544063174381) c3322tlrl c3322tlrr
noncomputable def c3322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62645820865) c3322tll c3322tlr
noncomputable def c3322trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x312800095562ab6002555b6ac76adbca2ab1dab6f2a0ac76adbca74a0002555b6a776adbca749ddab6f28aa776adbcac4b7dab6ea800776adbca829ddab6f2b12776adbca
noncomputable def c3322trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdab6dbf5559d2db6fd5560036dbf5558aadb6fd55682b6dbf555b12d80fd55674a0dbf555b12800fd556dab60025559d2800fd55674b603f555b12836fd556
noncomputable def c3322trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245596845398) c3322trlll c3322trllr
noncomputable def c3322trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a9ddab657a0a776ad95e82b09ab657b6ac26ad95e001ddab6579d2726ad95ec49c9ab657a0a726ad95e001c9ab6578aa726ad95eda9c9ab6578aac26ad95e
noncomputable def c3322trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x56d4000309c05555a7c270001569d20c00055b77179414000309f6ac76ad95e0154000120caac76ad95e749ddab657b12776ad95e82b1dab65795890000483
noncomputable def c3322trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3755804907870) c3322trlrl c3322trlrr
noncomputable def c3322trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3379525834070) c3322trll c3322trlr
noncomputable def c3322trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x56257ed60dc00055b7ebb03a57ed60dd4e95fb583793a57ed60dd4e91fb583793a47ed60dd589013583753a404d60de4e9013583703a47ed60dd5891fb5837
noncomputable def c3322trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93a556dfb0d58955b7ec3562556dfaec0e955b7ec353a556dfb0c0e955b7ebb53a556dfaed5b555b7ebb941556dfaec1b555b7ebb96d556dfaee4e955b7ebb
noncomputable def c3322trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906896059) c3322trrll c3322trrlr
noncomputable def c3322trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x941556dddbc1b555b776f96d556dfb8c00055b776f015556dddbe50555b7ee306d556dfb8e5b50007ee306d4001fb8d5b50007ee3015556dfb8d5b555b7ee3
noncomputable def c3322trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x56d556df1de5b555b7c77015556df1de50555b7c7706d556df1dd58955b776f9414001f1dd4e955b776f96d556dddbc0e955b776f93a556dddbe5b50007c77
noncomputable def c3322trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491785709423) c3322trrrl c3322trrrr
noncomputable def c3322trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2543962848995) c3322trrl c3322trrr
noncomputable def c3322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62546729015) c3322trl c3322trr
noncomputable def c3322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2005203082154) c3322tl c3322tr
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x36fd01fb56defda9fb5026bdab5356b4e90013569c0038000), (unpackWindows 28 3 5 0xc4b6e96f6adc15b2ab6006f6ac41582ab0ac4a4e929d203a58941d28624e749db53a0a7154e001d2da95b5036a941402a80028000), c3322t⟩
theorem c3322tllll_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tllll.values = true := by
  decide +kernel
theorem c3322tlllr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlllr.values = true := by
  decide +kernel
theorem c3322tlll_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003659905704) c3322tllll c3322tlllr (by decide +kernel) c3322tllll_closed c3322tlllr_closed
theorem c3322tllrl_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tllrl.values = true := by
  decide +kernel
theorem c3322tllrr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tllrr.values = true := by
  decide +kernel
theorem c3322tllr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22917373369) c3322tllrl c3322tllrr (by decide +kernel) c3322tllrl_closed c3322tllrr_closed
theorem c3322tll_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243909638856) c3322tlll c3322tllr (by decide +kernel) c3322tlll_closed c3322tllr_closed
theorem c3322tlrll_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlrll.values = true := by
  decide +kernel
theorem c3322tlrlr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlrlr.values = true := by
  decide +kernel
theorem c3322tlrl_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2591307816417) c3322tlrll c3322tlrlr (by decide +kernel) c3322tlrll_closed c3322tlrlr_closed
theorem c3322tlrrl_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlrrl.values = true := by
  decide +kernel
theorem c3322tlrrr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlrrr.values = true := by
  decide +kernel
theorem c3322tlrr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726570254) c3322tlrrl c3322tlrrr (by decide +kernel) c3322tlrrl_closed c3322tlrrr_closed
theorem c3322tlr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544063174381) c3322tlrl c3322tlrr (by decide +kernel) c3322tlrl_closed c3322tlrr_closed
theorem c3322tl_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62645820865) c3322tll c3322tlr (by decide +kernel) c3322tll_closed c3322tlr_closed
theorem c3322trlll_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trlll.values = true := by
  decide +kernel
theorem c3322trllr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trllr.values = true := by
  decide +kernel
theorem c3322trll_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245596845398) c3322trlll c3322trllr (by decide +kernel) c3322trlll_closed c3322trllr_closed
theorem c3322trlrl_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trlrl.values = true := by
  decide +kernel
theorem c3322trlrr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trlrr.values = true := by
  decide +kernel
theorem c3322trlr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3755804907870) c3322trlrl c3322trlrr (by decide +kernel) c3322trlrl_closed c3322trlrr_closed
theorem c3322trl_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3379525834070) c3322trll c3322trlr (by decide +kernel) c3322trll_closed c3322trlr_closed
theorem c3322trrll_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trrll.values = true := by
  decide +kernel
theorem c3322trrlr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trrlr.values = true := by
  decide +kernel
theorem c3322trrl_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906896059) c3322trrll c3322trrlr (by decide +kernel) c3322trrll_closed c3322trrlr_closed
theorem c3322trrrl_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trrrl.values = true := by
  decide +kernel
theorem c3322trrrr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trrrr.values = true := by
  decide +kernel
theorem c3322trrr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491785709423) c3322trrrl c3322trrrr (by decide +kernel) c3322trrrl_closed c3322trrrr_closed
theorem c3322trr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2543962848995) c3322trrl c3322trrr (by decide +kernel) c3322trrl_closed c3322trrr_closed
theorem c3322tr_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62546729015) c3322trl c3322trr (by decide +kernel) c3322trl_closed c3322trr_closed
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 2) c3322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2005203082154) c3322tl c3322tr (by decide +kernel) c3322tl_closed c3322tr_closed
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 6159989217
noncomputable def c3323tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca061d50009de094180027782f750009de0000000006000003ce9180000a0026aa3b750009de0
noncomputable def c3323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143b128013beb100009abce0a1db813bba9000004d5e56f7b813bba9edee04eeea650e813bba9
noncomputable def c3323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30552705) c3323tll c3323tlr
noncomputable def c3323trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8330000120eeac0000483eab0000120e50e800956ebdee00255bbb7b800956e876e00255b80550000483
noncomputable def c3323trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc4a0002595c05555e7c27562404d60fe1d50000c272ab09abe47ef750000c27edd4000309e5060000c27
noncomputable def c3323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90076291) c3323trl c3323trr
noncomputable def c3323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734958862) c3323tl c3323tr
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6af79d20026af38000), (unpackWindows 14 3 5 0x250e9558876fdbdef7bab12c4a128321d576eabdd402a80028000), c3323t⟩
theorem c3323tll_closed : every (GhostNGram.checkLocal c3323M c3323S 2) c3323tll.values = true := by
  decide +kernel
theorem c3323tlr_closed : every (GhostNGram.checkLocal c3323M c3323S 2) c3323tlr.values = true := by
  decide +kernel
theorem c3323tl_closed : every (GhostNGram.checkLocal c3323M c3323S 2) c3323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30552705) c3323tll c3323tlr (by decide +kernel) c3323tll_closed c3323tlr_closed
theorem c3323trl_closed : every (GhostNGram.checkLocal c3323M c3323S 2) c3323trl.values = true := by
  decide +kernel
theorem c3323trr_closed : every (GhostNGram.checkLocal c3323M c3323S 2) c3323trr.values = true := by
  decide +kernel
theorem c3323tr_closed : every (GhostNGram.checkLocal c3323M c3323S 2) c3323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90076291) c3323trl c3323trr (by decide +kernel) c3323trl_closed c3323trr_closed
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 2) c3323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734958862) c3323tl c3323tr (by decide +kernel) c3323tl_closed c3323tr_closed
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 8719989217
noncomputable def c3324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c0e0fc40fd0ff43f03fc0f3000c0c3033c00f1
noncomputable def c3324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fcccf0f33338fcec0cc3f3
noncomputable def c3324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3324tl c3324tr
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3324t⟩
theorem c3324tl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tl.values = true := by
  decide +kernel
theorem c3324tr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tr.values = true := by
  decide +kernel
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3324tl c3324tr (by decide +kernel) c3324tl_closed c3324tr_closed
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
