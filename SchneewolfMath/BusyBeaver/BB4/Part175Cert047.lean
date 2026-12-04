import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c4169M : Machine 4 := unpackMachine4 9059997217
noncomputable def c4169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c7c0f13fcc7f33103cc7ff31cccc7f0310ccc4f030000c300303c0c4f331
noncomputable def c4169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc3cf3033fc003f003fc0cf0c0f833c2fcf08f0c2cc3f7f002fc30b303e
noncomputable def c4169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4169tl c4169tr
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4169t⟩
theorem c4169tl_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tl.values = true := by
  decide +kernel
theorem c4169tr_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tr.values = true := by
  decide +kernel
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4169tl c4169tr (by decide +kernel) c4169tl_closed c4169tr_closed
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 9123997217
noncomputable def c4170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3310ccc733313ccc4f031000c0f030c00c7f031
noncomputable def c4170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13fcc7ff31003c43f31c3cc4cf31f3cc73f31
noncomputable def c4170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c4170tll c4170tlr
noncomputable def c4170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c20cf0b33c23cf08f0c2cc3f43002fc00bf0c2
noncomputable def c4170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf00f3f03cf30f3cc0cf3000fc003f003fc0cf
noncomputable def c4170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c4170trl c4170trr
noncomputable def c4170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4170tl c4170tr
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4170t⟩
theorem c4170tll_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170tll.values = true := by
  decide +kernel
theorem c4170tlr_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170tlr.values = true := by
  decide +kernel
theorem c4170tl_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c4170tll c4170tlr (by decide +kernel) c4170tll_closed c4170tlr_closed
theorem c4170trl_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170trl.values = true := by
  decide +kernel
theorem c4170trr_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170trr.values = true := by
  decide +kernel
theorem c4170tr_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c4170trl c4170trr (by decide +kernel) c4170trl_closed c4170trr_closed
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4170tl c4170tr (by decide +kernel) c4170tl_closed c4170tr_closed
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 9187997217
noncomputable def c4171tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc733313ccc7f031000c0f0303c0c43331
noncomputable def c4171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f700f10c3f7ff31c3cc7cf313fcc400f1
noncomputable def c4171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c4171tll c4171tlr
noncomputable def c4171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3c03cfc0f3cc0cff000fc00ff033c303eccf0bf3c2fc30b0002fc008f0c20cf080003
noncomputable def c4171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c4171tl c4171tr
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c4171t⟩
theorem c4171tll_closed : every (GhostNGram.checkLocal c4171M c4171S 2) c4171tll.values = true := by
  decide +kernel
theorem c4171tlr_closed : every (GhostNGram.checkLocal c4171M c4171S 2) c4171tlr.values = true := by
  decide +kernel
theorem c4171tl_closed : every (GhostNGram.checkLocal c4171M c4171S 2) c4171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c4171tll c4171tlr (by decide +kernel) c4171tll_closed c4171tlr_closed
theorem c4171tr_closed : every (GhostNGram.checkLocal c4171M c4171S 2) c4171tr.values = true := by
  decide +kernel
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 2) c4171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c4171tl c4171tr (by decide +kernel) c4171tl_closed c4171tr_closed
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 9379997217
noncomputable def c4172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310cc7cf0ffc0c310cc0f3000c0c30f0c3f30
noncomputable def c4172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf008cfdf3f4ffd3cf7f3dfcc40f10cf40fd
noncomputable def c4172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c4172tll c4172tlr
noncomputable def c4172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c30f0f003cc0c0c3ff08c3e330bcc23f08f3e
noncomputable def c4172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccfc03f30f033fccf
noncomputable def c4172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c4172trl c4172trr
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4172t⟩
theorem c4172tll_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tll.values = true := by
  decide +kernel
theorem c4172tlr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tlr.values = true := by
  decide +kernel
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c4172tll c4172tlr (by decide +kernel) c4172tll_closed c4172tlr_closed
theorem c4172trl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172trl.values = true := by
  decide +kernel
theorem c4172trr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172trr.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c4172trl c4172trr (by decide +kernel) c4172trl_closed c4172trr_closed
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
noncomputable def c4173M : Machine 4 := unpackMachine4 9763997217
noncomputable def c4173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c430fd3fcc7f33103cc7ff31cccc7f0310ccc73031000c0f0303c0c4f331
noncomputable def c4173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff0f3cc0cff00cfc00ff033c33c2fcf08f0c23c00bf002fc308303e
noncomputable def c4173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4173tl c4173tr
noncomputable def c4173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4173t⟩
theorem c4173tl_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173tl.values = true := by
  decide +kernel
theorem c4173tr_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173tr.values = true := by
  decide +kernel
theorem c4173t_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4173tl c4173tr (by decide +kernel) c4173tl_closed c4173tr_closed
noncomputable def c4173 : VerifiedNonhalting4 := ⟨c4173M,
  GhostNGram.check_neverHalts c4173M c4173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4173t_closed)⟩
noncomputable def c4174M : Machine 4 := unpackMachine4 9827997217
noncomputable def c4174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3f400f10c3f4ff310fcc73f31ffcc7f331cccc4f331fc0c400303c0c0f0310ccc40f31
noncomputable def c4174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cf00f3cc3cf3033fc033f003fc0cf0c0f8f3c2fcf0bf0c2fc008f0c20cf08c033
noncomputable def c4174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c4174tl c4174tr
noncomputable def c4174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4174t⟩
theorem c4174tl_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174tl.values = true := by
  decide +kernel
theorem c4174tr_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174tr.values = true := by
  decide +kernel
theorem c4174t_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c4174tl c4174tr (by decide +kernel) c4174tl_closed c4174tr_closed
noncomputable def c4174 : VerifiedNonhalting4 := ⟨c4174M,
  GhostNGram.check_neverHalts c4174M c4174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4174t_closed)⟩
noncomputable def c4175M : Machine 4 := unpackMachine4 10147997217
noncomputable def c4175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31f3c3ff000c3c30fcc0c31
noncomputable def c4175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bffdf00bf0233f7cfd0cf4f3dfcf4ffd
noncomputable def c4175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4175tll c4175tlr
noncomputable def c4175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf33303cf0f330f8f3e0f08fc2ff0b033
noncomputable def c4175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcc3c0cfc33fccf
noncomputable def c4175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c4175trl c4175trr
noncomputable def c4175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c4175tl c4175tr
noncomputable def c4175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4175t⟩
theorem c4175tll_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tll.values = true := by
  decide +kernel
theorem c4175tlr_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tlr.values = true := by
  decide +kernel
theorem c4175tl_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4175tll c4175tlr (by decide +kernel) c4175tll_closed c4175tlr_closed
theorem c4175trl_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175trl.values = true := by
  decide +kernel
theorem c4175trr_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175trr.values = true := by
  decide +kernel
theorem c4175tr_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c4175trl c4175trr (by decide +kernel) c4175trl_closed c4175trr_closed
theorem c4175t_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c4175tl c4175tr (by decide +kernel) c4175tl_closed c4175tr_closed
noncomputable def c4175 : VerifiedNonhalting4 := ⟨c4175M,
  GhostNGram.check_neverHalts c4175M c4175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4175t_closed)⟩
noncomputable def c4176M : Machine 4 := unpackMachine4 8996317237
noncomputable def c4176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc7ff31fc333ff0c3c3300f3103c33c3f0f0030f030000c3003000fc0ff0c
noncomputable def c4176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc3cf0cff8303ecc0fbf3fe0cf0830fdcc3f4fff1f03c40ff1fffc7f3c2
noncomputable def c4176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4176tl c4176tr
noncomputable def c4176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4176t⟩
theorem c4176tl_closed : every (GhostNGram.checkLocal c4176M c4176S 2) c4176tl.values = true := by
  decide +kernel
theorem c4176tr_closed : every (GhostNGram.checkLocal c4176M c4176S 2) c4176tr.values = true := by
  decide +kernel
theorem c4176t_closed : every (GhostNGram.checkLocal c4176M c4176S 2) c4176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4176tl c4176tr (by decide +kernel) c4176tl_closed c4176tr_closed
noncomputable def c4176 : VerifiedNonhalting4 := ⟨c4176M,
  GhostNGram.check_neverHalts c4176M c4176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4176t_closed)⟩
noncomputable def c4177M : Machine 4 := unpackMachine4 8996317257
noncomputable def c4177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc70f31c00c7cf0c000c7c03103c33c00c3c030000c000c0f030c00330f0c
noncomputable def c4177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfc0f3c303e0cf0b33c20c3f830fd0c00803f1003c700f1c0fc73002
noncomputable def c4177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c4177tl c4177tr
noncomputable def c4177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c4177t⟩
theorem c4177tl_closed : every (GhostNGram.checkLocal c4177M c4177S 2) c4177tl.values = true := by
  decide +kernel
theorem c4177tr_closed : every (GhostNGram.checkLocal c4177M c4177S 2) c4177tr.values = true := by
  decide +kernel
theorem c4177t_closed : every (GhostNGram.checkLocal c4177M c4177S 2) c4177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c4177tl c4177tr (by decide +kernel) c4177tl_closed c4177tr_closed
noncomputable def c4177 : VerifiedNonhalting4 := ⟨c4177M,
  GhostNGram.check_neverHalts c4177M c4177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4177t_closed)⟩
noncomputable def c4178M : Machine 4 := unpackMachine4 8996317277
noncomputable def c4178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc030c0cc7f3000c3c300cc3cf0
noncomputable def c4178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e3cf83c23ff40c23308fc2
noncomputable def c4178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4178tl c4178tr
noncomputable def c4178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4178t⟩
theorem c4178tl_closed : every (GhostNGram.checkLocal c4178M c4178S 1) c4178tl.values = true := by
  decide +kernel
theorem c4178tr_closed : every (GhostNGram.checkLocal c4178M c4178S 1) c4178tr.values = true := by
  decide +kernel
theorem c4178t_closed : every (GhostNGram.checkLocal c4178M c4178S 1) c4178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4178tl c4178tr (by decide +kernel) c4178tl_closed c4178tr_closed
noncomputable def c4178 : VerifiedNonhalting4 := ⟨c4178M,
  GhostNGram.check_neverHalts c4178M c4178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4178t_closed)⟩
noncomputable def c4179M : Machine 4 := unpackMachine4 8996317337
noncomputable def c4179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e3308cfd3ff4fc20cc7ff00c33f3000c3c30f3c00f1
noncomputable def c4179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4179t⟩
theorem c4179t_closed : every (GhostNGram.checkLocal c4179M c4179S 1) c4179t.values = true := by
  decide +kernel
noncomputable def c4179 : VerifiedNonhalting4 := ⟨c4179M,
  GhostNGram.check_neverHalts c4179M c4179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4179t_closed)⟩
noncomputable def c4180M : Machine 4 := unpackMachine4 8996317357
noncomputable def c4180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331003030c00c7cf000c3c30fcc3ff0
noncomputable def c4180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f08c3e3cf8f0233f4ffd3008cc2
noncomputable def c4180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4180tl c4180tr
noncomputable def c4180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4180t⟩
theorem c4180tl_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180tl.values = true := by
  decide +kernel
theorem c4180tr_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180tr.values = true := by
  decide +kernel
theorem c4180t_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4180tl c4180tr (by decide +kernel) c4180tl_closed c4180tr_closed
noncomputable def c4180 : VerifiedNonhalting4 := ⟨c4180M,
  GhostNGram.check_neverHalts c4180M c4180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4180t_closed)⟩
noncomputable def c4181M : Machine 4 := unpackMachine4 8996317377
noncomputable def c4181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc3e3cf8cc23ff40023f080f10c30331f3c0030f0c3f30ffc0cfd
noncomputable def c4181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4181t⟩
theorem c4181t_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181t.values = true := by
  decide +kernel
noncomputable def c4181 : VerifiedNonhalting4 := ⟨c4181M,
  GhostNGram.check_neverHalts c4181M c4181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4181t_closed)⟩
noncomputable def c4182M : Machine 4 := unpackMachine4 8996317457
noncomputable def c4182t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0c0f8f0fefc00833f10c3f433c203cc40f3cfc0c4f03c000c0f030fc0f000f1
noncomputable def c4182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4182t⟩
theorem c4182t_closed : every (GhostNGram.checkLocal c4182M c4182S 2) c4182t.values = true := by
  decide +kernel
noncomputable def c4182 : VerifiedNonhalting4 := ⟨c4182M,
  GhostNGram.check_neverHalts c4182M c4182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4182t_closed)⟩
noncomputable def c4183M : Machine 4 := unpackMachine4 8996317477
noncomputable def c4183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc23f08c3e0cc40f100c3c300cf0cfd
noncomputable def c4183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4183t⟩
theorem c4183t_closed : every (GhostNGram.checkLocal c4183M c4183S 1) c4183t.values = true := by
  decide +kernel
noncomputable def c4183 : VerifiedNonhalting4 := ⟨c4183M,
  GhostNGram.check_neverHalts c4183M c4183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4183t_closed)⟩
noncomputable def c4184M : Machine 4 := unpackMachine4 8996317537
noncomputable def c4184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cf0f033c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c4184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3cf3e3f08c3e33f8cfd3ff40f1fff03310fc4cc2
noncomputable def c4184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4184tl c4184tr
noncomputable def c4184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4184t⟩
theorem c4184tl_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tl.values = true := by
  decide +kernel
theorem c4184tr_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tr.values = true := by
  decide +kernel
theorem c4184t_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4184tl c4184tr (by decide +kernel) c4184tl_closed c4184tr_closed
noncomputable def c4184 : VerifiedNonhalting4 := ⟨c4184M,
  GhostNGram.check_neverHalts c4184M c4184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4184t_closed)⟩
noncomputable def c4185M : Machine 4 := unpackMachine4 8996317557
noncomputable def c4185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e3308cfd3ff4fc20cc7ff00cf3f3000c3c30f3c00f1
noncomputable def c4185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4185t⟩
theorem c4185t_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185t.values = true := by
  decide +kernel
noncomputable def c4185 : VerifiedNonhalting4 := ⟨c4185M,
  GhostNGram.check_neverHalts c4185M c4185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4185t_closed)⟩
noncomputable def c4186M : Machine 4 := unpackMachine4 8996317577
noncomputable def c4186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ff00cf3f3000c3c300cc3cf0
noncomputable def c4186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e3cf8cc233f4ffd0308fc2
noncomputable def c4186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4186tl c4186tr
noncomputable def c4186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4186t⟩
theorem c4186tl_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186tl.values = true := by
  decide +kernel
theorem c4186tr_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186tr.values = true := by
  decide +kernel
theorem c4186t_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4186tl c4186tr (by decide +kernel) c4186tl_closed c4186tr_closed
noncomputable def c4186 : VerifiedNonhalting4 := ⟨c4186M,
  GhostNGram.check_neverHalts c4186M c4186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4186t_closed)⟩
noncomputable def c4187M : Machine 4 := unpackMachine4 9380477217
noncomputable def c4187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff00cc7f3000c3c300cc3cf0
noncomputable def c4187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e030cfc233f4ffd3308c3e
noncomputable def c4187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4187tl c4187tr
noncomputable def c4187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4187t⟩
theorem c4187tl_closed : every (GhostNGram.checkLocal c4187M c4187S 1) c4187tl.values = true := by
  decide +kernel
theorem c4187tr_closed : every (GhostNGram.checkLocal c4187M c4187S 1) c4187tr.values = true := by
  decide +kernel
theorem c4187t_closed : every (GhostNGram.checkLocal c4187M c4187S 1) c4187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4187tl c4187tr (by decide +kernel) c4187tl_closed c4187tr_closed
noncomputable def c4187 : VerifiedNonhalting4 := ⟨c4187M,
  GhostNGram.check_neverHalts c4187M c4187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4187t_closed)⟩
noncomputable def c4188M : Machine 4 := unpackMachine4 9828477217
noncomputable def c4188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf3e03ccfc23ff4cc230f833d0cc40f1f3c0030f0c3f30ffc0cfd
noncomputable def c4188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4188t⟩
theorem c4188t_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188t.values = true := by
  decide +kernel
noncomputable def c4188 : VerifiedNonhalting4 := ⟨c4188M,
  GhostNGram.check_neverHalts c4188M c4188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4188t_closed)⟩
noncomputable def c4189M : Machine 4 := unpackMachine4 10148477217
noncomputable def c4189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c7cf000c3c30fcc3ff0
noncomputable def c4189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e03ccfc23ff4cc20f08c3e
noncomputable def c4189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4189tl c4189tr
noncomputable def c4189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4189t⟩
theorem c4189tl_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tl.values = true := by
  decide +kernel
theorem c4189tr_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tr.values = true := by
  decide +kernel
theorem c4189t_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4189tl c4189tr (by decide +kernel) c4189tl_closed c4189tr_closed
noncomputable def c4189 : VerifiedNonhalting4 := ⟨c4189M,
  GhostNGram.check_neverHalts c4189M c4189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4189t_closed)⟩
noncomputable def c4190M : Machine 4 := unpackMachine4 9380637217
noncomputable def c4190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc0331fcc0cf000c3c300cc3cf0
noncomputable def c4190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf8f3e0f0cfc20ff4ffd3308c3e
noncomputable def c4190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4190tl c4190tr
noncomputable def c4190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4190t⟩
theorem c4190tl_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tl.values = true := by
  decide +kernel
theorem c4190tr_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tr.values = true := by
  decide +kernel
theorem c4190t_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4190tl c4190tr (by decide +kernel) c4190tl_closed c4190tr_closed
noncomputable def c4190 : VerifiedNonhalting4 := ⟨c4190M,
  GhostNGram.check_neverHalts c4190M c4190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4190t_closed)⟩
noncomputable def c4191M : Machine 4 := unpackMachine4 10148637217
noncomputable def c4191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff7ff00cc40f133c3cf000c3c30fcc0ff0
noncomputable def c4191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c33e3cf83f30f08fc200083023308c3e
noncomputable def c4191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4191tl c4191tr
noncomputable def c4191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4191t⟩
theorem c4191tl_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191tl.values = true := by
  decide +kernel
theorem c4191tr_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191tr.values = true := by
  decide +kernel
theorem c4191t_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4191tl c4191tr (by decide +kernel) c4191tl_closed c4191tr_closed
noncomputable def c4191 : VerifiedNonhalting4 := ⟨c4191M,
  GhostNGram.check_neverHalts c4191M c4191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4191t_closed)⟩
noncomputable def c4192M : Machine 4 := unpackMachine4 8996797217
noncomputable def c4192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c433103c7cf000c3c30fcc3ff0
noncomputable def c4192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf800f0c3cfc23008f023308c3e
noncomputable def c4192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4192tl c4192tr
noncomputable def c4192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4192t⟩
theorem c4192tl_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192tl.values = true := by
  decide +kernel
theorem c4192tr_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192tr.values = true := by
  decide +kernel
theorem c4192t_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4192tl c4192tr (by decide +kernel) c4192tl_closed c4192tr_closed
noncomputable def c4192 : VerifiedNonhalting4 := ⟨c4192M,
  GhostNGram.check_neverHalts c4192M c4192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4192t_closed)⟩
noncomputable def c4193M : Machine 4 := unpackMachine4 8997117237
noncomputable def c4193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff31fc3300f313fcc7c00c000c300303c0c0f0cc
noncomputable def c4193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf0c0fb303e00f3c33f2f03c430fdcc3f7f3f2
noncomputable def c4193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4193tl c4193tr
noncomputable def c4193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4193t⟩
theorem c4193tl_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193tl.values = true := by
  decide +kernel
theorem c4193tr_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193tr.values = true := by
  decide +kernel
theorem c4193t_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4193tl c4193tr (by decide +kernel) c4193tl_closed c4193tr_closed
noncomputable def c4193 : VerifiedNonhalting4 := ⟨c4193M,
  GhostNGram.check_neverHalts c4193M c4193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4193t_closed)⟩
noncomputable def c4194M : Machine 4 := unpackMachine4 8997117337
noncomputable def c4194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff230f8f3e33f4ffdff3033103c4cf2
noncomputable def c4194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4194tl c4194tr
noncomputable def c4194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4194t⟩
theorem c4194tl_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194tl.values = true := by
  decide +kernel
theorem c4194tr_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194tr.values = true := by
  decide +kernel
theorem c4194t_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4194tl c4194tr (by decide +kernel) c4194tl_closed c4194tr_closed
noncomputable def c4194 : VerifiedNonhalting4 := ⟨c4194M,
  GhostNGram.check_neverHalts c4194M c4194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4194t_closed)⟩
noncomputable def c4195M : Machine 4 := unpackMachine4 8997117357
noncomputable def c4195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e3cf80cf3ff4cf230f4f3d33f4ff2
noncomputable def c4195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4195tl c4195tr
noncomputable def c4195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4195t⟩
theorem c4195tl_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195tl.values = true := by
  decide +kernel
theorem c4195tr_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195tr.values = true := by
  decide +kernel
theorem c4195t_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4195tl c4195tr (by decide +kernel) c4195tl_closed c4195tr_closed
noncomputable def c4195 : VerifiedNonhalting4 := ⟨c4195M,
  GhostNGram.check_neverHalts c4195M c4195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4195t_closed)⟩
noncomputable def c4196M : Machine 4 := unpackMachine4 8997117377
noncomputable def c4196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc3e3cf8cf233f4ffd3fc8331f333fccffc0030f0c3cf0f0300f1
noncomputable def c4196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4196t⟩
theorem c4196t_closed : every (GhostNGram.checkLocal c4196M c4196S 1) c4196t.values = true := by
  decide +kernel
noncomputable def c4196 : VerifiedNonhalting4 := ⟨c4196M,
  GhostNGram.check_neverHalts c4196M c4196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4196t_closed)⟩
noncomputable def c4197M : Machine 4 := unpackMachine4 8997117477
noncomputable def c4197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca066d98e286bc0166000db126d980036c4016687a1af26d9a1e86bc0000000060005380001809b4e00006000598e286bc
noncomputable def c4197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6cda38a1f35b36a1e87cd000a38a1f34b368e287cd6cda000e274002a1e87cd000038a8a04002800389d2cda000e274b36a1e87cd
noncomputable def c4197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35562113) c4197tll c4197tlr
noncomputable def c4197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb143e6a8b3680719a26cda01c6688002bd0f9aa6cdaf43e688b36c50f9a22cda0000e39b36800038e2cdaf43e689b36c50f9a2
noncomputable def c4197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26d980714370167143d0de6d9c50f437016601c50dc059bd0f4370000f43d45c000450f517000001c545e6d9bd0f437
noncomputable def c4197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671553962) c4197trl c4197trr
noncomputable def c4197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089550) c4197tl c4197tr
noncomputable def c4197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c6287bd0f1c5087a00018000), (unpackWindows 6 3 5 0x26d980b36cda59b40028000), c4197t⟩
theorem c4197tll_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197tll.values = true := by
  decide +kernel
theorem c4197tlr_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197tlr.values = true := by
  decide +kernel
theorem c4197tl_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35562113) c4197tll c4197tlr (by decide +kernel) c4197tll_closed c4197tlr_closed
theorem c4197trl_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197trl.values = true := by
  decide +kernel
theorem c4197trr_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197trr.values = true := by
  decide +kernel
theorem c4197tr_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671553962) c4197trl c4197trr (by decide +kernel) c4197trl_closed c4197trr_closed
theorem c4197t_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089550) c4197tl c4197tr (by decide +kernel) c4197tl_closed c4197tr_closed
noncomputable def c4197 : VerifiedNonhalting4 := ⟨c4197M,
  GhostNGram.check_neverHalts c4197M c4197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4197t_closed)⟩
noncomputable def c4198M : Machine 4 := unpackMachine4 8997117537
noncomputable def c4198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c4198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f8cfe3ff8cf203c43f133f4ff2
noncomputable def c4198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c4198tl c4198tr
noncomputable def c4198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4198t⟩
theorem c4198tl_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tl.values = true := by
  decide +kernel
theorem c4198tr_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tr.values = true := by
  decide +kernel
theorem c4198t_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c4198tl c4198tr (by decide +kernel) c4198tl_closed c4198tr_closed
noncomputable def c4198 : VerifiedNonhalting4 := ⟨c4198M,
  GhostNGram.check_neverHalts c4198M c4198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4198t_closed)⟩
noncomputable def c4199M : Machine 4 := unpackMachine4 8997117557
noncomputable def c4199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0f3ccf233f4ffd3fcbffc0cc7c3c00c3c30f3f00f1
noncomputable def c4199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4199t⟩
theorem c4199t_closed : every (GhostNGram.checkLocal c4199M c4199S 1) c4199t.values = true := by
  decide +kernel
noncomputable def c4199 : VerifiedNonhalting4 := ⟨c4199M,
  GhostNGram.check_neverHalts c4199M c4199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4199t_closed)⟩
noncomputable def c4200M : Machine 4 := unpackMachine4 8997117577
noncomputable def c4200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cf30f8cf23fc8cfe03c7ffc0cc7c3c00c3c30f3f0cfd
noncomputable def c4200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4200t⟩
theorem c4200t_closed : every (GhostNGram.checkLocal c4200M c4200S 1) c4200t.values = true := by
  decide +kernel
noncomputable def c4200 : VerifiedNonhalting4 := ⟨c4200M,
  GhostNGram.check_neverHalts c4200M c4200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4200t_closed)⟩
noncomputable def c4201M : Machine 4 := unpackMachine4 9125277217
noncomputable def c4201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dfcf40f100f7c3df3c3ff000c3c30fcc0331
noncomputable def c4201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf3e030cccf33c8ff2f3f4ffdfff4c3e
noncomputable def c4201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4201tl c4201tr
noncomputable def c4201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4201t⟩
theorem c4201tl_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201tl.values = true := by
  decide +kernel
theorem c4201tr_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201tr.values = true := by
  decide +kernel
theorem c4201t_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4201tl c4201tr (by decide +kernel) c4201tl_closed c4201tr_closed
noncomputable def c4201 : VerifiedNonhalting4 := ⟨c4201M,
  GhostNGram.check_neverHalts c4201M c4201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4201t_closed)⟩
noncomputable def c4202M : Machine 4 := unpackMachine4 9381277217
noncomputable def c4202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dfcf433103c7c3dfcc3cf000c3c300cc3ff0
noncomputable def c4202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf3e030cccf33c8ff2f3f4ffdfff4c3e
noncomputable def c4202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4202tl c4202tr
noncomputable def c4202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4202t⟩
theorem c4202tl_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tl.values = true := by
  decide +kernel
theorem c4202tr_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tr.values = true := by
  decide +kernel
theorem c4202t_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4202tl c4202tr (by decide +kernel) c4202tl_closed c4202tr_closed
noncomputable def c4202 : VerifiedNonhalting4 := ⟨c4202M,
  GhostNGram.check_neverHalts c4202M c4202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4202t_closed)⟩
noncomputable def c4203M : Machine 4 := unpackMachine4 9445277217
noncomputable def c4203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f40f1f0f433df3c3ff000c3c30fcc0331
noncomputable def c4203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c3333c3cf3fc8c3e3ff7ffd33c8f3e
noncomputable def c4203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4203tl c4203tr
noncomputable def c4203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4203t⟩
theorem c4203tl_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203tl.values = true := by
  decide +kernel
theorem c4203tr_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203tr.values = true := by
  decide +kernel
theorem c4203t_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4203tl c4203tr (by decide +kernel) c4203tl_closed c4203tr_closed
noncomputable def c4203 : VerifiedNonhalting4 := ⟨c4203M,
  GhostNGram.check_neverHalts c4203M c4203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4203t_closed)⟩
noncomputable def c4204M : Machine 4 := unpackMachine4 9509277217
noncomputable def c4204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f4f0fd0c3c43cf103cf7fff003cc7f030000c0f030fcfc000f1
noncomputable def c4204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf3fcf80cc300f3c3ff20c0f803323cff4fffd0cfc8f03e
noncomputable def c4204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c4204tl c4204tr
noncomputable def c4204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4204t⟩
theorem c4204tl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tl.values = true := by
  decide +kernel
theorem c4204tr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tr.values = true := by
  decide +kernel
theorem c4204t_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c4204tl c4204tr (by decide +kernel) c4204tl_closed c4204tr_closed
noncomputable def c4204 : VerifiedNonhalting4 := ⟨c4204M,
  GhostNGram.check_neverHalts c4204M c4204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4204t_closed)⟩
noncomputable def c4205M : Machine 4 := unpackMachine4 9573277217
noncomputable def c4205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f433dfcf7ff00cc7f3000c3c30f3c00f1
noncomputable def c4205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c303030cccf30f8f3efff4cf23fc8003
noncomputable def c4205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4205tl c4205tr
noncomputable def c4205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4205t⟩
theorem c4205tl_closed : every (GhostNGram.checkLocal c4205M c4205S 1) c4205tl.values = true := by
  decide +kernel
theorem c4205tr_closed : every (GhostNGram.checkLocal c4205M c4205S 1) c4205tr.values = true := by
  decide +kernel
theorem c4205t_closed : every (GhostNGram.checkLocal c4205M c4205S 1) c4205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4205tl c4205tr (by decide +kernel) c4205tl_closed c4205tr_closed
noncomputable def c4205 : VerifiedNonhalting4 := ⟨c4205M,
  GhostNGram.check_neverHalts c4205M c4205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4205t_closed)⟩
noncomputable def c4206M : Machine 4 := unpackMachine4 9765277217
noncomputable def c4206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf7ff00cc7f3000c3c30f3c00f1
noncomputable def c4206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf03cc0cf333cff230fbffdf3f4ffd33c8f3e
noncomputable def c4206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4206tl c4206tr
noncomputable def c4206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4206t⟩
theorem c4206tl_closed : every (GhostNGram.checkLocal c4206M c4206S 1) c4206tl.values = true := by
  decide +kernel
theorem c4206tr_closed : every (GhostNGram.checkLocal c4206M c4206S 1) c4206tr.values = true := by
  decide +kernel
theorem c4206t_closed : every (GhostNGram.checkLocal c4206M c4206S 1) c4206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4206tl c4206tr (by decide +kernel) c4206tl_closed c4206tr_closed
noncomputable def c4206 : VerifiedNonhalting4 := ⟨c4206M,
  GhostNGram.check_neverHalts c4206M c4206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4206t_closed)⟩
noncomputable def c4207M : Machine 4 := unpackMachine4 9829277217
noncomputable def c4207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f40f1f0f433df3c3ff000c3c30fcc0331
noncomputable def c4207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3333c3cf3fc8c3e3ff7ffd33c8f3e
noncomputable def c4207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4207tl c4207tr
noncomputable def c4207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4207t⟩
theorem c4207tl_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207tl.values = true := by
  decide +kernel
theorem c4207tr_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207tr.values = true := by
  decide +kernel
theorem c4207t_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4207tl c4207tr (by decide +kernel) c4207tl_closed c4207tr_closed
noncomputable def c4207 : VerifiedNonhalting4 := ⟨c4207M,
  GhostNGram.check_neverHalts c4207M c4207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4207t_closed)⟩
noncomputable def c4208M : Machine 4 := unpackMachine4 9893277217
noncomputable def c4208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4cfd00f7c3d0cf7ff00cc7f3000c3c30f3c00f1
noncomputable def c4208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf303cf0f333cc3e3cf8cf23ff7ffd3fc80f3
noncomputable def c4208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4208tl c4208tr
noncomputable def c4208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4208t⟩
theorem c4208tl_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tl.values = true := by
  decide +kernel
theorem c4208tr_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tr.values = true := by
  decide +kernel
theorem c4208t_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4208tl c4208tr (by decide +kernel) c4208tl_closed c4208tr_closed
noncomputable def c4208 : VerifiedNonhalting4 := ⟨c4208M,
  GhostNGram.check_neverHalts c4208M c4208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4208t_closed)⟩
noncomputable def c4209M : Machine 4 := unpackMachine4 10149277217
noncomputable def c4209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f40f1f0f433df3c3ff000c3c30fcc0331
noncomputable def c4209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf3e03ccccf0fc8ff23ff7ffd33c8c3e
noncomputable def c4209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4209tl c4209tr
noncomputable def c4209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4209t⟩
theorem c4209tl_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209tl.values = true := by
  decide +kernel
theorem c4209tr_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209tr.values = true := by
  decide +kernel
theorem c4209t_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4209tl c4209tr (by decide +kernel) c4209tl_closed c4209tr_closed
noncomputable def c4209 : VerifiedNonhalting4 := ⟨c4209M,
  GhostNGram.check_neverHalts c4209M c4209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4209t_closed)⟩
noncomputable def c4210M : Machine 4 := unpackMachine4 10213277217
noncomputable def c4210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f40f1f0f433df3c3ff000c3c30fcc0331
noncomputable def c4210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0f30fccccf3fc8c3e3ff7ffd33c8f3e
noncomputable def c4210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4210tl c4210tr
noncomputable def c4210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4210t⟩
theorem c4210tl_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210tl.values = true := by
  decide +kernel
theorem c4210tr_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210tr.values = true := by
  decide +kernel
theorem c4210t_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4210tl c4210tr (by decide +kernel) c4210tl_closed c4210tr_closed
noncomputable def c4210 : VerifiedNonhalting4 := ⟨c4210M,
  GhostNGram.check_neverHalts c4210M c4210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4210t_closed)⟩
noncomputable def c4211M : Machine 4 := unpackMachine4 8997437257
noncomputable def c4211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f7ff31003c430fdf00c40f31000c0f030fc030ff31
noncomputable def c4211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3c3fbf0fe00f3ff3f23c0cbf0320cfc8303e
noncomputable def c4211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c4211tl c4211tr
noncomputable def c4211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4211t⟩
theorem c4211tl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tl.values = true := by
  decide +kernel
theorem c4211tr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tr.values = true := by
  decide +kernel
theorem c4211t_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c4211tl c4211tr (by decide +kernel) c4211tl_closed c4211tr_closed
noncomputable def c4211 : VerifiedNonhalting4 := ⟨c4211M,
  GhostNGram.check_neverHalts c4211M c4211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4211t_closed)⟩
noncomputable def c4212M : Machine 4 := unpackMachine4 8997437277
noncomputable def c4212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c800f10c3f730fd03cc4ff31000c0f030fc033ff31
noncomputable def c4212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3c3fbf0fe00f3ff3f23c0cbf0320cfc8303e
noncomputable def c4212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c4212tl c4212tr
noncomputable def c4212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4212t⟩
theorem c4212tl_closed : every (GhostNGram.checkLocal c4212M c4212S 2) c4212tl.values = true := by
  decide +kernel
theorem c4212tr_closed : every (GhostNGram.checkLocal c4212M c4212S 2) c4212tr.values = true := by
  decide +kernel
theorem c4212t_closed : every (GhostNGram.checkLocal c4212M c4212S 2) c4212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c4212tl c4212tr (by decide +kernel) c4212tl_closed c4212tr_closed
noncomputable def c4212 : VerifiedNonhalting4 := ⟨c4212M,
  GhostNGram.check_neverHalts c4212M c4212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4212t_closed)⟩
noncomputable def c4213M : Machine 4 := unpackMachine4 8997437337
noncomputable def c4213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fe00f3c33f2003c430fd0c0f8f00cfc030000c000c0f0300c0300f31
noncomputable def c4213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4213t⟩
theorem c4213t_closed : every (GhostNGram.checkLocal c4213M c4213S 2) c4213t.values = true := by
  decide +kernel
noncomputable def c4213 : VerifiedNonhalting4 := ⟨c4213M,
  GhostNGram.check_neverHalts c4213M c4213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4213t_closed)⟩
noncomputable def c4214M : Machine 4 := unpackMachine4 8997437457
noncomputable def c4214t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f803cffc0c833f20c0f80f31003c7f03c000c0f030fc0c430fd
noncomputable def c4214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4214t⟩
theorem c4214t_closed : every (GhostNGram.checkLocal c4214M c4214S 2) c4214t.values = true := by
  decide +kernel
noncomputable def c4214 : VerifiedNonhalting4 := ⟨c4214M,
  GhostNGram.check_neverHalts c4214M c4214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4214t_closed)⟩
noncomputable def c4215M : Machine 4 := unpackMachine4 8997437477
noncomputable def c4215t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe00f3ff0320cfc8303e03cc400f1000c0f030fc0f030fd
noncomputable def c4215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4215t⟩
theorem c4215t_closed : every (GhostNGram.checkLocal c4215M c4215S 2) c4215t.values = true := by
  decide +kernel
noncomputable def c4215 : VerifiedNonhalting4 := ⟨c4215M,
  GhostNGram.check_neverHalts c4215M c4215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4215t_closed)⟩
noncomputable def c4216M : Machine 4 := unpackMachine4 8997437537
noncomputable def c4216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffcffff00ffc3cff3f3fc0fff0f0fcfc3f00ff0000c0f030fc0f033fc
noncomputable def c4216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff803cf0cff8f3fe0fff83ff20c0f830fd003c40ff10cfc8f0fe
noncomputable def c4216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c4216tl c4216tr
noncomputable def c4216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4216t⟩
theorem c4216tl_closed : every (GhostNGram.checkLocal c4216M c4216S 2) c4216tl.values = true := by
  decide +kernel
theorem c4216tr_closed : every (GhostNGram.checkLocal c4216M c4216S 2) c4216tr.values = true := by
  decide +kernel
theorem c4216t_closed : every (GhostNGram.checkLocal c4216M c4216S 2) c4216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c4216tl c4216tr (by decide +kernel) c4216tl_closed c4216tr_closed
noncomputable def c4216 : VerifiedNonhalting4 := ⟨c4216M,
  GhostNGram.check_neverHalts c4216M c4216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4216t_closed)⟩
noncomputable def c4217M : Machine 4 := unpackMachine4 8997437577
noncomputable def c4217t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c33f20c0f8f0fe03cc400f1000c0f030fc0f030fd
noncomputable def c4217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4217t⟩
theorem c4217t_closed : every (GhostNGram.checkLocal c4217M c4217S 2) c4217t.values = true := by
  decide +kernel
noncomputable def c4217 : VerifiedNonhalting4 := ⟨c4217M,
  GhostNGram.check_neverHalts c4217M c4217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4217t_closed)⟩
noncomputable def c4218M : Machine 4 := unpackMachine4 8997597217
noncomputable def c4218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f130f4f3df3c3ff000c3c30fcc0331
noncomputable def c4218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cf3cfbc0f33c8ff230fbf0f
noncomputable def c4218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4218tl c4218tr
noncomputable def c4218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4218t⟩
theorem c4218tl_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218tl.values = true := by
  decide +kernel
theorem c4218tr_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218tr.values = true := by
  decide +kernel
theorem c4218t_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4218tl c4218tr (by decide +kernel) c4218tl_closed c4218tr_closed
noncomputable def c4218 : VerifiedNonhalting4 := ⟨c4218M,
  GhostNGram.check_neverHalts c4218M c4218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4218t_closed)⟩
noncomputable def c4219M : Machine 4 := unpackMachine4 8997917237
noncomputable def c4219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f83cf33f4cf23fc83cc0cc400c00c3c3003300f1
noncomputable def c4219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4219t⟩
theorem c4219t_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219t.values = true := by
  decide +kernel
noncomputable def c4219 : VerifiedNonhalting4 := ⟨c4219M,
  GhostNGram.check_neverHalts c4219M c4219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4219t_closed)⟩
noncomputable def c4220M : Machine 4 := unpackMachine4 8997917297
noncomputable def c4220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc8c3e0cc40f100c3c300f30cfd
noncomputable def c4220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4220t⟩
theorem c4220t_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220t.values = true := by
  decide +kernel
noncomputable def c4220 : VerifiedNonhalting4 := ⟨c4220M,
  GhostNGram.check_neverHalts c4220M c4220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4220t_closed)⟩
noncomputable def c4221M : Machine 4 := unpackMachine4 8997917337
noncomputable def c4221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc3e3cf8cf233f4ffd3fc8331ffc03ccfcc0030f0c0330f3c00f1
noncomputable def c4221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4221t⟩
theorem c4221t_closed : every (GhostNGram.checkLocal c4221M c4221S 1) c4221t.values = true := by
  decide +kernel
noncomputable def c4221 : VerifiedNonhalting4 := ⟨c4221M,
  GhostNGram.check_neverHalts c4221M c4221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4221t_closed)⟩
noncomputable def c4222M : Machine 4 := unpackMachine4 8997917357
noncomputable def c4222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf23fc8c3e0cc40f100c3c300f30cfd
noncomputable def c4222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4222t⟩
theorem c4222t_closed : every (GhostNGram.checkLocal c4222M c4222S 1) c4222t.values = true := by
  decide +kernel
noncomputable def c4222 : VerifiedNonhalting4 := ⟨c4222M,
  GhostNGram.check_neverHalts c4222M c4222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4222t_closed)⟩
noncomputable def c4223M : Machine 4 := unpackMachine4 8997917377
noncomputable def c4223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30331fc33ccc0f33cf0ffc3f3000c3c3003c3c0c
noncomputable def c4223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3cc3e3cf8cfe0cc8cf20fc4cfd3ff4ff2
noncomputable def c4223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4223tl c4223tr
noncomputable def c4223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4223t⟩
theorem c4223tl_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223tl.values = true := by
  decide +kernel
theorem c4223tr_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223tr.values = true := by
  decide +kernel
theorem c4223t_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4223tl c4223tr (by decide +kernel) c4223tl_closed c4223tr_closed
noncomputable def c4223 : VerifiedNonhalting4 := ⟨c4223M,
  GhostNGram.check_neverHalts c4223M c4223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4223t_closed)⟩
noncomputable def c4224M : Machine 4 := unpackMachine4 8997917457
noncomputable def c4224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f3cffd33c8ff20cc40f100c3c300ff0cfd
noncomputable def c4224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4224t⟩
theorem c4224t_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224t.values = true := by
  decide +kernel
noncomputable def c4224 : VerifiedNonhalting4 := ⟨c4224M,
  GhostNGram.check_neverHalts c4224M c4224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4224t_closed)⟩
noncomputable def c4225M : Machine 4 := unpackMachine4 8997917477
noncomputable def c4225tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x366000e3526998eaa8d49a66aadd3100d9aab74c49a66000e3500002ab76949a663add312713800018000000000600053800018000003adda500d98eb74c4
noncomputable def c4225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b348eaaacd001a3aaab353388003a9d6ce2000ea753348eaaacd0000aaa8a040000eae2819a66aaaa3500d9aaaa8d40000000ca040028003a9d
noncomputable def c4225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58400090324) c4225tll c4225tlr
noncomputable def c4225trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b38d555baa000a01d6ee9b388075baa000b5556ea9338d555baa4ce20000e39b38800038e6cd2aaaab34006aaaaacd000a0000e393388075baa
noncomputable def c4225trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26998075547036601d551e699d5555270367555549c00055555376cd35556778006d5559de6cd201d677800680759de4cd355567780000075717
noncomputable def c4225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319763401182) c4225trl c4225trr
noncomputable def c4225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319807658701) c4225tl c4225tr
noncomputable def c4225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aaa807555543aa80018000), (unpackWindows 9 3 5 0x1b39a66d9c5338800d6cd299a40028000), c4225t⟩
theorem c4225tll_closed : every (GhostNGram.checkLocal c4225M c4225S 2) c4225tll.values = true := by
  decide +kernel
theorem c4225tlr_closed : every (GhostNGram.checkLocal c4225M c4225S 2) c4225tlr.values = true := by
  decide +kernel
theorem c4225tl_closed : every (GhostNGram.checkLocal c4225M c4225S 2) c4225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58400090324) c4225tll c4225tlr (by decide +kernel) c4225tll_closed c4225tlr_closed
theorem c4225trl_closed : every (GhostNGram.checkLocal c4225M c4225S 2) c4225trl.values = true := by
  decide +kernel
theorem c4225trr_closed : every (GhostNGram.checkLocal c4225M c4225S 2) c4225trr.values = true := by
  decide +kernel
theorem c4225tr_closed : every (GhostNGram.checkLocal c4225M c4225S 2) c4225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319763401182) c4225trl c4225trr (by decide +kernel) c4225trl_closed c4225trr_closed
theorem c4225t_closed : every (GhostNGram.checkLocal c4225M c4225S 2) c4225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319807658701) c4225tl c4225tr (by decide +kernel) c4225tl_closed c4225tr_closed
noncomputable def c4225 : VerifiedNonhalting4 := ⟨c4225M,
  GhostNGram.check_neverHalts c4225M c4225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4225t_closed)⟩
noncomputable def c4226M : Machine 4 := unpackMachine4 8997917537
noncomputable def c4226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c4226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f8cfe3ff8cf203c43f133f4ff2
noncomputable def c4226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c4226tl c4226tr
noncomputable def c4226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4226t⟩
theorem c4226tl_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226tl.values = true := by
  decide +kernel
theorem c4226tr_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226tr.values = true := by
  decide +kernel
theorem c4226t_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c4226tl c4226tr (by decide +kernel) c4226tl_closed c4226tr_closed
noncomputable def c4226 : VerifiedNonhalting4 := ⟨c4226M,
  GhostNGram.check_neverHalts c4226M c4226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4226t_closed)⟩
noncomputable def c4227M : Machine 4 := unpackMachine4 8997917557
noncomputable def c4227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7cfc00c3c30f0f03fc
noncomputable def c4227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8ff233f4ffd33c8c3e
noncomputable def c4227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4227tl c4227tr
noncomputable def c4227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4227t⟩
theorem c4227tl_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227tl.values = true := by
  decide +kernel
theorem c4227tr_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227tr.values = true := by
  decide +kernel
theorem c4227t_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4227tl c4227tr (by decide +kernel) c4227tl_closed c4227tr_closed
noncomputable def c4227 : VerifiedNonhalting4 := ⟨c4227M,
  GhostNGram.check_neverHalts c4227M c4227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4227t_closed)⟩
noncomputable def c4228M : Machine 4 := unpackMachine4 8997917577
noncomputable def c4228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff3ffc0cc7c3c00c3c300fc3cfc
noncomputable def c4228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8ff233f4cf20fc8c3e
noncomputable def c4228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4228tl c4228tr
noncomputable def c4228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4228t⟩
theorem c4228tl_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228tl.values = true := by
  decide +kernel
theorem c4228tr_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228tr.values = true := by
  decide +kernel
theorem c4228t_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4228tl c4228tr (by decide +kernel) c4228tl_closed c4228tr_closed
noncomputable def c4228 : VerifiedNonhalting4 := ⟨c4228M,
  GhostNGram.check_neverHalts c4228M c4228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4228t_closed)⟩
noncomputable def c4229M : Machine 4 := unpackMachine4 9382077217
noncomputable def c4229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff00cc7f3000c3c300cc3cf0
noncomputable def c4229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0f0cff20ff4ffd33c8c3e
noncomputable def c4229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4229tl c4229tr
noncomputable def c4229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4229t⟩
theorem c4229tl_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229tl.values = true := by
  decide +kernel
theorem c4229tr_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229tr.values = true := by
  decide +kernel
theorem c4229t_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4229tl c4229tr (by decide +kernel) c4229tl_closed c4229tr_closed
noncomputable def c4229 : VerifiedNonhalting4 := ⟨c4229M,
  GhostNGram.check_neverHalts c4229M c4229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4229t_closed)⟩
noncomputable def c4230M : Machine 4 := unpackMachine4 9510077217
noncomputable def c4230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f433103c7cf000c3c30fcc3ff0
noncomputable def c4230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0f0cff23ff433233c8c3e
noncomputable def c4230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4230tl c4230tr
noncomputable def c4230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4230t⟩
theorem c4230tl_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tl.values = true := by
  decide +kernel
theorem c4230tr_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tr.values = true := by
  decide +kernel
theorem c4230t_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4230tl c4230tr (by decide +kernel) c4230tl_closed c4230tr_closed
noncomputable def c4230 : VerifiedNonhalting4 := ⟨c4230M,
  GhostNGram.check_neverHalts c4230M c4230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4230t_closed)⟩
noncomputable def c4231M : Machine 4 := unpackMachine4 8998237237
noncomputable def c4231tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc0cf3333cc3cf30c0cc000c0f030c0033c0cc
noncomputable def c4231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13fcc7ff31003c43f31c3cc4cf31f3cc73f31
noncomputable def c4231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c4231tll c4231tlr
noncomputable def c4231trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffe0c0f80ffec3ff8f3f2cc3f433f2ccfcbf3f2
noncomputable def c4231trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3f03cf30f3ffffe0fffb3ffe3fff803cf
noncomputable def c4231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249854) c4231trl c4231trr
noncomputable def c4231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4231tl c4231tr
noncomputable def c4231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4231t⟩
theorem c4231tll_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231tll.values = true := by
  decide +kernel
theorem c4231tlr_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231tlr.values = true := by
  decide +kernel
theorem c4231tl_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c4231tll c4231tlr (by decide +kernel) c4231tll_closed c4231tlr_closed
theorem c4231trl_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231trl.values = true := by
  decide +kernel
theorem c4231trr_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231trr.values = true := by
  decide +kernel
theorem c4231tr_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249854) c4231trl c4231trr (by decide +kernel) c4231trl_closed c4231trr_closed
theorem c4231t_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4231tl c4231tr (by decide +kernel) c4231tl_closed c4231tr_closed
noncomputable def c4231 : VerifiedNonhalting4 := ⟨c4231M,
  GhostNGram.check_neverHalts c4231M c4231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4231t_closed)⟩
noncomputable def c4232M : Machine 4 := unpackMachine4 8998237337
noncomputable def c4232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310c30ccc3f33cf000c3c30fcc3ff0
noncomputable def c4232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0ff8ff233f4ffd33c8c3e
noncomputable def c4232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4232tl c4232tr
noncomputable def c4232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4232t⟩
theorem c4232tl_closed : every (GhostNGram.checkLocal c4232M c4232S 1) c4232tl.values = true := by
  decide +kernel
theorem c4232tr_closed : every (GhostNGram.checkLocal c4232M c4232S 1) c4232tr.values = true := by
  decide +kernel
theorem c4232t_closed : every (GhostNGram.checkLocal c4232M c4232S 1) c4232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4232tl c4232tr (by decide +kernel) c4232tl_closed c4232tr_closed
noncomputable def c4232 : VerifiedNonhalting4 := ⟨c4232M,
  GhostNGram.check_neverHalts c4232M c4232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4232t_closed)⟩
noncomputable def c4233M : Machine 4 := unpackMachine4 8998237397
noncomputable def c4233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f13330fcc00c7ff03033f3000c3c30f3c0f0c
noncomputable def c4233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cf03f83fe003cff230f8f323ff4c3233c8f3e
noncomputable def c4233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4233tl c4233tr
noncomputable def c4233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4233t⟩
theorem c4233tl_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233tl.values = true := by
  decide +kernel
theorem c4233tr_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233tr.values = true := by
  decide +kernel
theorem c4233t_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4233tl c4233tr (by decide +kernel) c4233tl_closed c4233tr_closed
noncomputable def c4233 : VerifiedNonhalting4 := ⟨c4233M,
  GhostNGram.check_neverHalts c4233M c4233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4233t_closed)⟩
noncomputable def c4234M : Machine 4 := unpackMachine4 8998237477
noncomputable def c4234t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff803cf3c3f833f20c0fbf0fe0c3f40f31003c7f03c000c0f0300cff3f032
noncomputable def c4234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4234t⟩
theorem c4234t_closed : every (GhostNGram.checkLocal c4234M c4234S 2) c4234t.values = true := by
  decide +kernel
noncomputable def c4234 : VerifiedNonhalting4 := ⟨c4234M,
  GhostNGram.check_neverHalts c4234M c4234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4234t_closed)⟩
noncomputable def c4235M : Machine 4 := unpackMachine4 8998237497
noncomputable def c4235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf4cfd0cc40f130f7ff033f3f3000c3c30f3c0ffc
noncomputable def c4235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3ff0f033fccf3cf83fe33c8ff230fbc0f
noncomputable def c4235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4235tl c4235tr
noncomputable def c4235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4235t⟩
theorem c4235tl_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235tl.values = true := by
  decide +kernel
theorem c4235tr_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235tr.values = true := by
  decide +kernel
theorem c4235t_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4235tl c4235tr (by decide +kernel) c4235tl_closed c4235tr_closed
noncomputable def c4235 : VerifiedNonhalting4 := ⟨c4235M,
  GhostNGram.check_neverHalts c4235M c4235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4235t_closed)⟩
noncomputable def c4236M : Machine 4 := unpackMachine4 8998237537
noncomputable def c4236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f83fe3ff8ff20fc4cfd33c8c3e
noncomputable def c4236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4236tl c4236tr
noncomputable def c4236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4236t⟩
theorem c4236tl_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236tl.values = true := by
  decide +kernel
theorem c4236tr_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236tr.values = true := by
  decide +kernel
theorem c4236t_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4236tl c4236tr (by decide +kernel) c4236tl_closed c4236tr_closed
noncomputable def c4236 : VerifiedNonhalting4 := ⟨c4236M,
  GhostNGram.check_neverHalts c4236M c4236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4236t_closed)⟩
noncomputable def c4237M : Machine 4 := unpackMachine4 8998237577
noncomputable def c4237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83cf33c8ff230f833103c4cfc00c3c303ff0cfd
noncomputable def c4237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4237t⟩
theorem c4237t_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237t.values = true := by
  decide +kernel
noncomputable def c4237 : VerifiedNonhalting4 := ⟨c4237M,
  GhostNGram.check_neverHalts c4237M c4237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4237t_closed)⟩
noncomputable def c4238M : Machine 4 := unpackMachine4 8998237597
noncomputable def c4238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83cf33c8ff230f833103c4cfc00c3c303ff0cfd
noncomputable def c4238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4238t⟩
theorem c4238t_closed : every (GhostNGram.checkLocal c4238M c4238S 1) c4238t.values = true := by
  decide +kernel
noncomputable def c4238 : VerifiedNonhalting4 := ⟨c4238M,
  GhostNGram.check_neverHalts c4238M c4238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4238t_closed)⟩
noncomputable def c4239M : Machine 4 := unpackMachine4 8998397217
noncomputable def c4239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33c8ff230f80f100c3c300cc4cfd
noncomputable def c4239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4239t⟩
theorem c4239t_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239t.values = true := by
  decide +kernel
noncomputable def c4239 : VerifiedNonhalting4 := ⟨c4239M,
  GhostNGram.check_neverHalts c4239M c4239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4239t_closed)⟩
noncomputable def c4240M : Machine 4 := unpackMachine4 10275517237
noncomputable def c4240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4fff1fc33000f1f03c7c3f0f0030f030000c3003000fc0f0cc
noncomputable def c4240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff0f3f303e0cffbf3fe3fc0bff020c3f730fd03c08303e
noncomputable def c4240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c4240tl c4240tr
noncomputable def c4240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4240t⟩
theorem c4240tl_closed : every (GhostNGram.checkLocal c4240M c4240S 2) c4240tl.values = true := by
  decide +kernel
theorem c4240tr_closed : every (GhostNGram.checkLocal c4240M c4240S 2) c4240tr.values = true := by
  decide +kernel
theorem c4240t_closed : every (GhostNGram.checkLocal c4240M c4240S 2) c4240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c4240tl c4240tr (by decide +kernel) c4240tl_closed c4240tr_closed
noncomputable def c4240 : VerifiedNonhalting4 := ⟨c4240M,
  GhostNGram.check_neverHalts c4240M c4240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4240t_closed)⟩
noncomputable def c4241M : Machine 4 := unpackMachine4 10275517297
noncomputable def c4241tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1348eb985404d2000e151334800385404ef5cd72e133b8075cb8000d5cd72e133bd735cb8000c01d72e26960075ca89a595cd72a133480001800000000060005480001809a5800032a013b8075cb8
noncomputable def c4241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cd39ae66c40098eb9add4cd23ae66c533480199b104d23ae66c4134e6b99b19a66000ea9400066b9999000a000ea94000000328104d39ae6151334e6b985400003ae666413480199b1
noncomputable def c4241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319778359380) c4241tll c4241tlr
noncomputable def c4241trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cd23aa9908134e6aa6424cd2002990a699e6aeba604d200299081348eaa6429a663abae98002800048e00263abae980000eae30200279ae6b76699e6b9add00019ab8c08009e6aeba6
noncomputable def c4241trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9a6001d559e698573556704d35cd5d3d334807574f00015cd5d3d334d73574f000001d5c5e699d7354e69a60000143e69980754e69a66000139800980754e600275cd5398134807574f
noncomputable def c4241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319870572098) c4241trl c4241trr
noncomputable def c4241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652560399069) c4241tl c4241tr
noncomputable def c4241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x335c8eb9ae6a01d40018000), (unpackWindows 6 3 5 0x269980134cd209a40028000), c4241t⟩
theorem c4241tll_closed : every (GhostNGram.checkLocal c4241M c4241S 2) c4241tll.values = true := by
  decide +kernel
theorem c4241tlr_closed : every (GhostNGram.checkLocal c4241M c4241S 2) c4241tlr.values = true := by
  decide +kernel
theorem c4241tl_closed : every (GhostNGram.checkLocal c4241M c4241S 2) c4241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319778359380) c4241tll c4241tlr (by decide +kernel) c4241tll_closed c4241tlr_closed
theorem c4241trl_closed : every (GhostNGram.checkLocal c4241M c4241S 2) c4241trl.values = true := by
  decide +kernel
theorem c4241trr_closed : every (GhostNGram.checkLocal c4241M c4241S 2) c4241trr.values = true := by
  decide +kernel
theorem c4241tr_closed : every (GhostNGram.checkLocal c4241M c4241S 2) c4241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319870572098) c4241trl c4241trr (by decide +kernel) c4241trl_closed c4241trr_closed
theorem c4241t_closed : every (GhostNGram.checkLocal c4241M c4241S 2) c4241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652560399069) c4241tl c4241tr (by decide +kernel) c4241tl_closed c4241tr_closed
noncomputable def c4241 : VerifiedNonhalting4 := ⟨c4241M,
  GhostNGram.check_neverHalts c4241M c4241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4241t_closed)⟩
noncomputable def c4242M : Machine 4 := unpackMachine4 10275517337
noncomputable def c4242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0c0030c0cf033cf00fc3f3000c3c3003c3ff0
noncomputable def c4242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3cc3e3cf8cfe33f4ffdff300f10fc4302
noncomputable def c4242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4242tl c4242tr
noncomputable def c4242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4242t⟩
theorem c4242tl_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242tl.values = true := by
  decide +kernel
theorem c4242tr_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242tr.values = true := by
  decide +kernel
theorem c4242t_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4242tl c4242tr (by decide +kernel) c4242tl_closed c4242tr_closed
noncomputable def c4242 : VerifiedNonhalting4 := ⟨c4242M,
  GhostNGram.check_neverHalts c4242M c4242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4242t_closed)⟩
noncomputable def c4243M : Machine 4 := unpackMachine4 10275517357
noncomputable def c4243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f1f033f0cf333cf00fc3f3000c3c3003c3ff0
noncomputable def c4243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3e33f8ffe3ff430230f4f3d33f4c3e
noncomputable def c4243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4243tl c4243tr
noncomputable def c4243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4243t⟩
theorem c4243tl_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243tl.values = true := by
  decide +kernel
theorem c4243tr_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243tr.values = true := by
  decide +kernel
theorem c4243t_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4243tl c4243tr (by decide +kernel) c4243tl_closed c4243tr_closed
noncomputable def c4243 : VerifiedNonhalting4 := ⟨c4243M,
  GhostNGram.check_neverHalts c4243M c4243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4243t_closed)⟩
noncomputable def c4244M : Machine 4 := unpackMachine4 10275517377
noncomputable def c4244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3003c03f0
noncomputable def c4244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf8cfe3ff83020fc4cfd3ff4c3e
noncomputable def c4244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4244tl c4244tr
noncomputable def c4244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4244t⟩
theorem c4244tl_closed : every (GhostNGram.checkLocal c4244M c4244S 1) c4244tl.values = true := by
  decide +kernel
theorem c4244tr_closed : every (GhostNGram.checkLocal c4244M c4244S 1) c4244tr.values = true := by
  decide +kernel
theorem c4244t_closed : every (GhostNGram.checkLocal c4244M c4244S 1) c4244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4244tl c4244tr (by decide +kernel) c4244tl_closed c4244tr_closed
noncomputable def c4244 : VerifiedNonhalting4 := ⟨c4244M,
  GhostNGram.check_neverHalts c4244M c4244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4244t_closed)⟩
noncomputable def c4245M : Machine 4 := unpackMachine4 10275517437
noncomputable def c4245tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d52000ead2eba800048c4d52000ead005580001800000000060135480001805d520000602a9a800048c
noncomputable def c4245tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5f79ee7b01357e7b9ec05d5f9ee7b01757b7b9ec05d5e01b7b0017d806dec04d5edee7b0017db7b9ec0
noncomputable def c4245tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158610624) c4245tlll c4245tllr
noncomputable def c4245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca06a9ae7b94f4baeb9ee53d2a9ab7b94f4aa6a01b53d2eba806d4f4baeadee53d1754f73dae405d636f6b91354f73dae44d5236f6b9000337b9ec8000d9ee7b201758003ae45d5236f6b90175f73dae4
noncomputable def c4245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805805768) c4245tll c4245tlr
noncomputable def c4245trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaebdcf72f6eba8dbdcbdaa6bdcf72f40028003cad0001dcf6e66a9a80036a5baea000da96a9a8dbdcbd
noncomputable def c4245trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaebdcc1e9aeba8db07a6aa6bdcc1e98002800058e002fdcf73b40000f323020001dcc8c0aa9a8db07a6
noncomputable def c4245trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3101416685) c4245trll c4245trlr
noncomputable def c4245trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19ee657c175e7b98570000dee657d354e7b98575d52dee615c175b7b98575d539ee615c175806d8574d5201b615d754806d857002f9ee57d800bf730dae002e01e57d800bb7b95f6000001e645d354b7b9857
noncomputable def c4245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3101363630) c4245trl c4245trr
noncomputable def c4245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15981465) c4245tl c4245tr
noncomputable def c4245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xee7a36f73dcb7b900f201b40018000), (unpackWindows 8 3 5 0x2f75d6a9a82eb5d529aa40028000), c4245t⟩
theorem c4245tlll_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245tlll.values = true := by
  decide +kernel
theorem c4245tllr_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245tllr.values = true := by
  decide +kernel
theorem c4245tll_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158610624) c4245tlll c4245tllr (by decide +kernel) c4245tlll_closed c4245tllr_closed
theorem c4245tlr_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245tlr.values = true := by
  decide +kernel
theorem c4245tl_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805805768) c4245tll c4245tlr (by decide +kernel) c4245tll_closed c4245tlr_closed
theorem c4245trll_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245trll.values = true := by
  decide +kernel
theorem c4245trlr_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245trlr.values = true := by
  decide +kernel
theorem c4245trl_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3101416685) c4245trll c4245trlr (by decide +kernel) c4245trll_closed c4245trlr_closed
theorem c4245trr_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245trr.values = true := by
  decide +kernel
theorem c4245tr_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3101363630) c4245trl c4245trr (by decide +kernel) c4245trl_closed c4245trr_closed
theorem c4245t_closed : every (GhostNGram.checkLocal c4245M c4245S 2) c4245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15981465) c4245tl c4245tr (by decide +kernel) c4245tl_closed c4245tr_closed
noncomputable def c4245 : VerifiedNonhalting4 := ⟨c4245M,
  GhostNGram.check_neverHalts c4245M c4245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4245t_closed)⟩
noncomputable def c4246M : Machine 4 := unpackMachine4 10275517457
noncomputable def c4246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fdfc0f430fd003c4f3fc3fff00ff13ffc0f3f003fc0f0f0000c0f03000fc0f0fc
noncomputable def c4246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf00f3c3ffe3c33cf3cf0fcf8303e0ccfbfffdfcff43ffd03c0833fe
noncomputable def c4246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4246tl c4246tr
noncomputable def c4246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4246t⟩
theorem c4246tl_closed : every (GhostNGram.checkLocal c4246M c4246S 2) c4246tl.values = true := by
  decide +kernel
theorem c4246tr_closed : every (GhostNGram.checkLocal c4246M c4246S 2) c4246tr.values = true := by
  decide +kernel
theorem c4246t_closed : every (GhostNGram.checkLocal c4246M c4246S 2) c4246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4246tl c4246tr (by decide +kernel) c4246tl_closed c4246tr_closed
noncomputable def c4246 : VerifiedNonhalting4 := ⟨c4246M,
  GhostNGram.check_neverHalts c4246M c4246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4246t_closed)⟩
noncomputable def c4247M : Machine 4 := unpackMachine4 10275517477
noncomputable def c4247tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x452000df312f48e777cc000c01ceec00034ef3bb04bd2000df3011a8073ba84beb3bceea12f480001800000000060005480001804bea01ceea011acef3ba8
noncomputable def c4247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2239de755e97de779d58a5e000e695e978e779d58a5e39de7540005e77899000a000e69400000032814bd379ddf30114de777cc000039de265e9780039a5
noncomputable def c4247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74237573068) c4247tll c4247tlr
noncomputable def c4247trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a5f79aaa98008de6aaa68a5e39aaa980088e6aaa67a5f79aaa99e97800048e8a5e00012380005e6c302002379de7540000e6c302000a0001239e978e6aaa6
noncomputable def c4247trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x114cef353f00013bcd91d2f4807353f045201cd4fd2f4cef353f8a5f3bcd378008cef34de8a5e01cd37800880734de7a5f3bcd3780000073617
noncomputable def c4247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102252745950) c4247trl c4247trr
noncomputable def c4247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377229236693) c4247tl c4247tr
noncomputable def c4247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3b8e779de601cc0018000), (unpackWindows 7 3 5 0x46297bd2f045297a40028000), c4247t⟩
theorem c4247tll_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247tll.values = true := by
  decide +kernel
theorem c4247tlr_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247tlr.values = true := by
  decide +kernel
theorem c4247tl_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74237573068) c4247tll c4247tlr (by decide +kernel) c4247tll_closed c4247tlr_closed
theorem c4247trl_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247trl.values = true := by
  decide +kernel
theorem c4247trr_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247trr.values = true := by
  decide +kernel
theorem c4247tr_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102252745950) c4247trl c4247trr (by decide +kernel) c4247trl_closed c4247trr_closed
theorem c4247t_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377229236693) c4247tl c4247tr (by decide +kernel) c4247tl_closed c4247tr_closed
noncomputable def c4247 : VerifiedNonhalting4 := ⟨c4247M,
  GhostNGram.check_neverHalts c4247M c4247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4247t_closed)⟩
noncomputable def c4248M : Machine 4 := unpackMachine4 10275517537
noncomputable def c4248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff03f000c3c3003c3c3c
noncomputable def c4248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff830203c43f133f4c3e
noncomputable def c4248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4248tl c4248tr
noncomputable def c4248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4248t⟩
theorem c4248tl_closed : every (GhostNGram.checkLocal c4248M c4248S 1) c4248tl.values = true := by
  decide +kernel
theorem c4248tr_closed : every (GhostNGram.checkLocal c4248M c4248S 1) c4248tr.values = true := by
  decide +kernel
theorem c4248t_closed : every (GhostNGram.checkLocal c4248M c4248S 1) c4248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4248tl c4248tr (by decide +kernel) c4248tl_closed c4248tr_closed
noncomputable def c4248 : VerifiedNonhalting4 := ⟨c4248M,
  GhostNGram.check_neverHalts c4248M c4248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4248t_closed)⟩
noncomputable def c4249M : Machine 4 := unpackMachine4 10275517557
noncomputable def c4249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff830233f4ffd30f80f1f3f3ffc0fc0030f0c00f0f0f03f1
noncomputable def c4249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4249t⟩
theorem c4249t_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249t.values = true := by
  decide +kernel
noncomputable def c4249 : VerifiedNonhalting4 := ⟨c4249M,
  GhostNGram.check_neverHalts c4249M c4249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4249t_closed)⟩
noncomputable def c4250M : Machine 4 := unpackMachine4 10275517577
noncomputable def c4250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffe0c083f133f4c3efff3c3cf3f00f000c3c300fc00f1
noncomputable def c4250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4250t⟩
theorem c4250t_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250t.values = true := by
  decide +kernel
noncomputable def c4250 : VerifiedNonhalting4 := ⟨c4250M,
  GhostNGram.check_neverHalts c4250M c4250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4250t_closed)⟩
noncomputable def c4251M : Machine 4 := unpackMachine4 10275677237
noncomputable def c4251tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfd50000e592dfa807947477f601e7b01dfa800040c37f601e7b02dfd8079ec0aa2400010324d58000180ab560000603f54000018000000000601124000018001560000600dfa800040c
noncomputable def c4251tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6f8f3dced43be3cf73b400b67b9fc1000c01e7f06a870079fc1aa2d9ee7f040028003cad449a000f2b5dfa80036a1aa24000da84dfa80036a1b7ea000da87f568003cad
noncomputable def c4251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4251tll c4251tlr
noncomputable def c4251trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x116f8f30dd60001dcc2d690ef8f30dd6fd503cc1d2806f8f30dd605be3cc375bf56800058e0001dcc2c68002800058e45be3cf73b40000f30302449a000163bf547730b3a
noncomputable def c4251trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb67b987faa2d9ee61fc00367b987f77ea01e60dedfa8079837aa1d9ee61fc0000079817aa2401e60dc16f8f3dae601be000eb990ef8003ae645be3cf6b98dfa8079837
noncomputable def c4251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4352000592730) c4251trl c4251trr
noncomputable def c4251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98666011885) c4251tl c4251tr
noncomputable def c4251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf3dcf7201e40018000), (unpackWindows 17 3 5 0x22df05be877c06fd516002d6fd5dfa9bf5aa25543bf56a24dfd5000180028000), c4251t⟩
theorem c4251tll_closed : every (GhostNGram.checkLocal c4251M c4251S 2) c4251tll.values = true := by
  decide +kernel
theorem c4251tlr_closed : every (GhostNGram.checkLocal c4251M c4251S 2) c4251tlr.values = true := by
  decide +kernel
theorem c4251tl_closed : every (GhostNGram.checkLocal c4251M c4251S 2) c4251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4251tll c4251tlr (by decide +kernel) c4251tll_closed c4251tlr_closed
theorem c4251trl_closed : every (GhostNGram.checkLocal c4251M c4251S 2) c4251trl.values = true := by
  decide +kernel
theorem c4251trr_closed : every (GhostNGram.checkLocal c4251M c4251S 2) c4251trr.values = true := by
  decide +kernel
theorem c4251tr_closed : every (GhostNGram.checkLocal c4251M c4251S 2) c4251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4352000592730) c4251trl c4251trr (by decide +kernel) c4251trl_closed c4251trr_closed
theorem c4251t_closed : every (GhostNGram.checkLocal c4251M c4251S 2) c4251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98666011885) c4251tl c4251tr (by decide +kernel) c4251tl_closed c4251tr_closed
noncomputable def c4251 : VerifiedNonhalting4 := ⟨c4251M,
  GhostNGram.check_neverHalts c4251M c4251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4251t_closed)⟩
noncomputable def c4252M : Machine 4 := unpackMachine4 10275677257
noncomputable def c4252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f403f130fc7c3f1300c7c031000c0f0303c03000f1
noncomputable def c4252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3f30fe00f3cc3cf3fc08303e03c083f02cfc0830fe
noncomputable def c4252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c4252tl c4252tr
noncomputable def c4252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c4252t⟩
theorem c4252tl_closed : every (GhostNGram.checkLocal c4252M c4252S 2) c4252tl.values = true := by
  decide +kernel
theorem c4252tr_closed : every (GhostNGram.checkLocal c4252M c4252S 2) c4252tr.values = true := by
  decide +kernel
theorem c4252t_closed : every (GhostNGram.checkLocal c4252M c4252S 2) c4252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c4252tl c4252tr (by decide +kernel) c4252tl_closed c4252tr_closed
noncomputable def c4252 : VerifiedNonhalting4 := ⟨c4252M,
  GhostNGram.check_neverHalts c4252M c4252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4252t_closed)⟩
noncomputable def c4253M : Machine 4 := unpackMachine4 10275677277
noncomputable def c4253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3002cc3f7c002f0fc703f130fc430fdc03c4c031003c4f00c000c0f030c00c403f1
noncomputable def c4253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3fc3cf00f3c30fecc3fb03cf3fc083f02cfc08cf0203c0b0f02f3c08303e
noncomputable def c4253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c4253tl c4253tr
noncomputable def c4253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c4253t⟩
theorem c4253tl_closed : every (GhostNGram.checkLocal c4253M c4253S 2) c4253tl.values = true := by
  decide +kernel
theorem c4253tr_closed : every (GhostNGram.checkLocal c4253M c4253S 2) c4253tr.values = true := by
  decide +kernel
theorem c4253t_closed : every (GhostNGram.checkLocal c4253M c4253S 2) c4253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c4253tl c4253tr (by decide +kernel) c4253tl_closed c4253tr_closed
noncomputable def c4253 : VerifiedNonhalting4 := ⟨c4253M,
  GhostNGram.check_neverHalts c4253M c4253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4253t_closed)⟩
noncomputable def c4254M : Machine 4 := unpackMachine4 10275677337
noncomputable def c4254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c4254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf3e33f8ffe3ff430203c43f133f4c3e
noncomputable def c4254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4254tl c4254tr
noncomputable def c4254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4254t⟩
theorem c4254tl_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254tl.values = true := by
  decide +kernel
theorem c4254tr_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254tr.values = true := by
  decide +kernel
theorem c4254t_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4254tl c4254tr (by decide +kernel) c4254tl_closed c4254tr_closed
noncomputable def c4254 : VerifiedNonhalting4 := ⟨c4254M,
  GhostNGram.check_neverHalts c4254M c4254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4254t_closed)⟩
noncomputable def c4255M : Machine 4 := unpackMachine4 10275677357
noncomputable def c4255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c4255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfe3ff80cf0c08c3e3cf4cfd3ff4f3e
noncomputable def c4255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4255tl c4255tr
noncomputable def c4255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4255t⟩
theorem c4255tl_closed : every (GhostNGram.checkLocal c4255M c4255S 1) c4255tl.values = true := by
  decide +kernel
theorem c4255tr_closed : every (GhostNGram.checkLocal c4255M c4255S 1) c4255tr.values = true := by
  decide +kernel
theorem c4255t_closed : every (GhostNGram.checkLocal c4255M c4255S 1) c4255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4255tl c4255tr (by decide +kernel) c4255tl_closed c4255tr_closed
noncomputable def c4255 : VerifiedNonhalting4 := ⟨c4255M,
  GhostNGram.check_neverHalts c4255M c4255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4255t_closed)⟩
noncomputable def c4256M : Machine 4 := unpackMachine4 10275677377
noncomputable def c4256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff33ff000c3c30f3c3c0c
noncomputable def c4256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8c3e33f4ffd0c08f3e
noncomputable def c4256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4256tl c4256tr
noncomputable def c4256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4256t⟩
theorem c4256tl_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256tl.values = true := by
  decide +kernel
theorem c4256tr_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256tr.values = true := by
  decide +kernel
theorem c4256t_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4256tl c4256tr (by decide +kernel) c4256tl_closed c4256tr_closed
noncomputable def c4256 : VerifiedNonhalting4 := ⟨c4256M,
  GhostNGram.check_neverHalts c4256M c4256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4256t_closed)⟩
noncomputable def c4257M : Machine 4 := unpackMachine4 10275677457
noncomputable def c4257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f730fd00fc4c3f1f0fc7c031fc0c4f03c000c0f030300c400f1
noncomputable def c4257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cf0c3fb30fe00f3cff02ffc083f02fc0080f02cfc08303e
noncomputable def c4257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c4257tl c4257tr
noncomputable def c4257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4257t⟩
theorem c4257tl_closed : every (GhostNGram.checkLocal c4257M c4257S 2) c4257tl.values = true := by
  decide +kernel
theorem c4257tr_closed : every (GhostNGram.checkLocal c4257M c4257S 2) c4257tr.values = true := by
  decide +kernel
theorem c4257t_closed : every (GhostNGram.checkLocal c4257M c4257S 2) c4257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c4257tl c4257tr (by decide +kernel) c4257tl_closed c4257tr_closed
noncomputable def c4257 : VerifiedNonhalting4 := ⟨c4257M,
  GhostNGram.check_neverHalts c4257M c4257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4257t_closed)⟩
noncomputable def c4258M : Machine 4 := unpackMachine4 10275677477
noncomputable def c4258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f7300230fc7c3f10c3f7c031003c4f03c000c0f030300c403f1
noncomputable def c4258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3c30fecc3f803cf3fc0bff0203c083f02cfc08303e
noncomputable def c4258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c4258tl c4258tr
noncomputable def c4258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4258t⟩
theorem c4258tl_closed : every (GhostNGram.checkLocal c4258M c4258S 2) c4258tl.values = true := by
  decide +kernel
theorem c4258tr_closed : every (GhostNGram.checkLocal c4258M c4258S 2) c4258tr.values = true := by
  decide +kernel
theorem c4258t_closed : every (GhostNGram.checkLocal c4258M c4258S 2) c4258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c4258tl c4258tr (by decide +kernel) c4258tl_closed c4258tr_closed
noncomputable def c4258 : VerifiedNonhalting4 := ⟨c4258M,
  GhostNGram.check_neverHalts c4258M c4258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4258t_closed)⟩
noncomputable def c4259M : Machine 4 := unpackMachine4 10275677537
noncomputable def c4259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c4259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff830203c43f133f4c3e
noncomputable def c4259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4259tl c4259tr
noncomputable def c4259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4259t⟩
theorem c4259tl_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259tl.values = true := by
  decide +kernel
theorem c4259tr_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259tr.values = true := by
  decide +kernel
theorem c4259t_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4259tl c4259tr (by decide +kernel) c4259tl_closed c4259tr_closed
noncomputable def c4259 : VerifiedNonhalting4 := ⟨c4259M,
  GhostNGram.check_neverHalts c4259M c4259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4259t_closed)⟩
noncomputable def c4260M : Machine 4 := unpackMachine4 10275677557
noncomputable def c4260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cf30f8ffd0c08cfe0fc7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c4260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4260t⟩
theorem c4260t_closed : every (GhostNGram.checkLocal c4260M c4260S 1) c4260t.values = true := by
  decide +kernel
noncomputable def c4260 : VerifiedNonhalting4 := ⟨c4260M,
  GhostNGram.check_neverHalts c4260M c4260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4260t_closed)⟩
noncomputable def c4261M : Machine 4 := unpackMachine4 10275677577
noncomputable def c4261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3cc3e33f430233fbffc03c7c3c00c3c30f3f03f1
noncomputable def c4261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4261t⟩
theorem c4261t_closed : every (GhostNGram.checkLocal c4261M c4261S 1) c4261t.values = true := by
  decide +kernel
noncomputable def c4261 : VerifiedNonhalting4 := ⟨c4261M,
  GhostNGram.check_neverHalts c4261M c4261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4261t_closed)⟩
noncomputable def c4262M : Machine 4 := unpackMachine4 10275837257
noncomputable def c4262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300203c0b0002cc3f400023000800f1c03c4300c000c0f030300c430fd
noncomputable def c4262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f3cc3cf003fb00fe00f3f03c230f0b3f0233c083f0200f08303e
noncomputable def c4262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c4262tl c4262tr
noncomputable def c4262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c4262t⟩
theorem c4262tl_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262tl.values = true := by
  decide +kernel
theorem c4262tr_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262tr.values = true := by
  decide +kernel
theorem c4262t_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c4262tl c4262tr (by decide +kernel) c4262tl_closed c4262tr_closed
noncomputable def c4262 : VerifiedNonhalting4 := ⟨c4262M,
  GhostNGram.check_neverHalts c4262M c4262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4262t_closed)⟩
noncomputable def c4263M : Machine 4 := unpackMachine4 10275837277
noncomputable def c4263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0020c3f40002c000800f1000c0f0300c03300f1
noncomputable def c4263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3c00fe00f3f03c2c3c08cf0200f08303e
noncomputable def c4263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c4263tl c4263tr
noncomputable def c4263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c4263t⟩
theorem c4263tl_closed : every (GhostNGram.checkLocal c4263M c4263S 2) c4263tl.values = true := by
  decide +kernel
theorem c4263tr_closed : every (GhostNGram.checkLocal c4263M c4263S 2) c4263tr.values = true := by
  decide +kernel
theorem c4263t_closed : every (GhostNGram.checkLocal c4263M c4263S 2) c4263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c4263tl c4263tr (by decide +kernel) c4263tl_closed c4263tr_closed
noncomputable def c4263 : VerifiedNonhalting4 := ⟨c4263M,
  GhostNGram.check_neverHalts c4263M c4263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4263t_closed)⟩
noncomputable def c4264M : Machine 4 := unpackMachine4 10275837337
noncomputable def c4264t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe00f3c0f0200f08303e0c03000f1000c0f0300003030fd
noncomputable def c4264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4264t⟩
theorem c4264t_closed : every (GhostNGram.checkLocal c4264M c4264S 2) c4264t.values = true := by
  decide +kernel
noncomputable def c4264 : VerifiedNonhalting4 := ⟨c4264M,
  GhostNGram.check_neverHalts c4264M c4264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4264t_closed)⟩
noncomputable def c4265M : Machine 4 := unpackMachine4 10275837397
noncomputable def c4265t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cf00f08303e003f830fd00008300c000c0f030003c40f02
noncomputable def c4265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4265t⟩
theorem c4265t_closed : every (GhostNGram.checkLocal c4265M c4265S 2) c4265t.values = true := by
  decide +kernel
noncomputable def c4265 : VerifiedNonhalting4 := ⟨c4265M,
  GhostNGram.check_neverHalts c4265M c4265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4265t_closed)⟩
noncomputable def c4266M : Machine 4 := unpackMachine4 10275837437
noncomputable def c4266t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c03c20c0f800fe003c430fd000c0f0300c0f00f02
noncomputable def c4266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4266t⟩
theorem c4266t_closed : every (GhostNGram.checkLocal c4266M c4266S 2) c4266t.values = true := by
  decide +kernel
noncomputable def c4266 : VerifiedNonhalting4 := ⟨c4266M,
  GhostNGram.check_neverHalts c4266M c4266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4266t_closed)⟩
noncomputable def c4267M : Machine 4 := unpackMachine4 10275837457
noncomputable def c4267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000830fd0000b00023c0c400f1000c0f0300c0f300f1
noncomputable def c4267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cf0c0f800fe00f3c03c203c0b0f02f3c0b03c2
noncomputable def c4267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c4267tl c4267tr
noncomputable def c4267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c4267t⟩
theorem c4267tl_closed : every (GhostNGram.checkLocal c4267M c4267S 2) c4267tl.values = true := by
  decide +kernel
theorem c4267tr_closed : every (GhostNGram.checkLocal c4267M c4267S 2) c4267tr.values = true := by
  decide +kernel
theorem c4267t_closed : every (GhostNGram.checkLocal c4267M c4267S 2) c4267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c4267tl c4267tr (by decide +kernel) c4267tl_closed c4267tr_closed
noncomputable def c4267 : VerifiedNonhalting4 := ⟨c4267M,
  GhostNGram.check_neverHalts c4267M c4267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4267t_closed)⟩
noncomputable def c4268M : Machine 4 := unpackMachine4 10275837477
noncomputable def c4268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0020c3f40002c000800f1000c0f0300c0f300f1
noncomputable def c4268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cf0c0f800fe00f3c03c203c0b0f02f3c0b03c2
noncomputable def c4268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c4268tl c4268tr
noncomputable def c4268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c4268t⟩
theorem c4268tl_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268tl.values = true := by
  decide +kernel
theorem c4268tr_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268tr.values = true := by
  decide +kernel
theorem c4268t_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c4268tl c4268tr (by decide +kernel) c4268tl_closed c4268tr_closed
noncomputable def c4268 : VerifiedNonhalting4 := ⟨c4268M,
  GhostNGram.check_neverHalts c4268M c4268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4268t_closed)⟩
noncomputable def c4269M : Machine 4 := unpackMachine4 10275837537
noncomputable def c4269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc0fff033fc3c3f003fc3cff0303c003f003f0000c0f03003fc030fc
noncomputable def c4269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffe00f3c33fe003f803fe03ff803c203f0830fd003c40ff103c08303e
noncomputable def c4269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c4269tl c4269tr
noncomputable def c4269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c4269t⟩
theorem c4269tl_closed : every (GhostNGram.checkLocal c4269M c4269S 2) c4269tl.values = true := by
  decide +kernel
theorem c4269tr_closed : every (GhostNGram.checkLocal c4269M c4269S 2) c4269tr.values = true := by
  decide +kernel
theorem c4269t_closed : every (GhostNGram.checkLocal c4269M c4269S 2) c4269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c4269tl c4269tr (by decide +kernel) c4269tl_closed c4269tr_closed
noncomputable def c4269 : VerifiedNonhalting4 := ⟨c4269M,
  GhostNGram.check_neverHalts c4269M c4269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4269t_closed)⟩
noncomputable def c4270M : Machine 4 := unpackMachine4 10275837577
noncomputable def c4270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c03c20c0f800fe003c430fd000c0f0300c0f00f02
noncomputable def c4270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4270t⟩
theorem c4270t_closed : every (GhostNGram.checkLocal c4270M c4270S 2) c4270t.values = true := by
  decide +kernel
noncomputable def c4270 : VerifiedNonhalting4 := ⟨c4270M,
  GhostNGram.check_neverHalts c4270M c4270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4270t_closed)⟩
noncomputable def c4271M : Machine 4 := unpackMachine4 10403997217
noncomputable def c4271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cf0c08c3e030c0fd33f40f100c3c3000f43fd
noncomputable def c4271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4271t⟩
theorem c4271t_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271t.values = true := by
  decide +kernel
noncomputable def c4271 : VerifiedNonhalting4 := ⟨c4271M,
  GhostNGram.check_neverHalts c4271M c4271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4271t_closed)⟩
noncomputable def c4272M : Machine 4 := unpackMachine4 10659997217
noncomputable def c4272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c3c330f8ffd0c08f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4272t⟩
theorem c4272t_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272t.values = true := by
  decide +kernel
noncomputable def c4272 : VerifiedNonhalting4 := ⟨c4272M,
  GhostNGram.check_neverHalts c4272M c4272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4272t_closed)⟩
noncomputable def c4273M : Machine 4 := unpackMachine4 11043997217
noncomputable def c4273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf30f80f30fcccfd3ff40f100c3c3030f4302
noncomputable def c4273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4273t⟩
theorem c4273t_closed : every (GhostNGram.checkLocal c4273M c4273S 1) c4273t.values = true := by
  decide +kernel
noncomputable def c4273 : VerifiedNonhalting4 := ⟨c4273M,
  GhostNGram.check_neverHalts c4273M c4273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4273t_closed)⟩
noncomputable def c4274M : Machine 4 := unpackMachine4 11427997217
noncomputable def c4274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e03cc3f333f430200c3c3003c43c2
noncomputable def c4274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4274t⟩
theorem c4274t_closed : every (GhostNGram.checkLocal c4274M c4274S 1) c4274t.values = true := by
  decide +kernel
noncomputable def c4274 : VerifiedNonhalting4 := ⟨c4274M,
  GhostNGram.check_neverHalts c4274M c4274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4274t_closed)⟩
noncomputable def c4275M : Machine 4 := unpackMachine4 10276317217
noncomputable def c4275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83cf3ff430230fbff003c7f3000c3c30f3c0cfd
noncomputable def c4275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4275t⟩
theorem c4275t_closed : every (GhostNGram.checkLocal c4275M c4275S 1) c4275t.values = true := by
  decide +kernel
noncomputable def c4275 : VerifiedNonhalting4 := ⟨c4275M,
  GhostNGram.check_neverHalts c4275M c4275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4275t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
