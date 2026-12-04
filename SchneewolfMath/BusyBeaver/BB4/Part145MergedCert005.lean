import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4137M : Machine 4 := unpackMachine4 15417436477
noncomputable def c4137tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd9db1ad50156005d7840001db1281000a76c5eb40099db1abd2ad600031700558007c5c00000000600002800040c000a03b71100000003281
noncomputable def c4137tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3635dcf0000d8d77bc05c0007bb62ad6001db88000362f9972af00002e7800280076a201500000e096bc0000382000003b625805580ed8ae
noncomputable def c4137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672101857) c4137tl c4137tr
noncomputable def c4137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6203b40038000), (unpackWindows 4 3 5 0x2ad602ac0028000), c4137t⟩
theorem c4137tl_closed : every (GhostNGram.checkLocal c4137M c4137S 2) c4137tl.values = true := by
  decide +kernel
theorem c4137tr_closed : every (GhostNGram.checkLocal c4137M c4137S 2) c4137tr.values = true := by
  decide +kernel
theorem c4137t_closed : every (GhostNGram.checkLocal c4137M c4137S 2) c4137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672101857) c4137tl c4137tr (by decide +kernel) c4137tl_closed c4137tr_closed
noncomputable def c4137 : VerifiedNonhalting4 := ⟨c4137M,
  GhostNGram.check_neverHalts c4137M c4137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4137t_closed)⟩
noncomputable def c4138M : Machine 4 := unpackMachine4 20537436477
noncomputable def c4138tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x5000edd4c2ad6b6ce3572c5ad6b6ce3572c0156b6ce3572c000ab6ce3572c0016b6ce3572c02d6b6ce3572c000056ce3572c000006ce35714000006ce3572c000050000040c0000000000180000006ce35180000056ce3540c0000b6ce3572c
noncomputable def c4138tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xab3b671d7c0016b3b671d7c5ad6b000edd7402d6b000edd742ad6b000edd740000b3b671d7c000ab00007d640156b00000d645ad6b00000d642ad6b01db3d5c0156b01db3d5c02d6b01db3d5c5ad6b01db3d5c5ad6b00007d64
noncomputable def c4138tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1559104273756) c4138tlll c4138tllr
noncomputable def c4138tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2d6b01db38ad2ad6b01db38ad0016b01db38ad0000b01db38ad000ab01db38ad0156b01db38ad000056ce3f5a1000009c6a32810000001db32815ad6b3b671d7c02d6b3b671d7c2ad6b3b671d7c00000000032810000501db38ad
noncomputable def c4138tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x156b3b6775e902d6b3b6775e9000ab3b6775e95ad6b6ce3f5b90000b3b6775e90016b3b6775e902d6b6ce3f5b90016b6ce3f5b90156b6ce3f5b90000b6ce3f5b9000006ce3f5b9000056ce3f5b9000ab6ce3f5b92ad6b6ce3f5b9
noncomputable def c4138tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1598049987803309) c4138tlrl c4138tlrr
noncomputable def c4138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23550302297468) c4138tll c4138tlr
noncomputable def c4138trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2ad6b01dbd5e95ad6b01dbd5e90156b01dbd5e95ad6b000f95e90016b01dbd5e902d6b01dbd5e902d6b000f95e95ad6b000195e900005000f95e902d6b000195e95ad6b3b6775e9000ab000195e92ad6b000195e92ad6b000f95e9
noncomputable def c4138trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xba00007cb65ad7a00007cb62ad6b000ed9ae0156b000ed9ae02d6b000ed9ae5ad6b000ed9ae000ab000ed9ae5ad7a00000c9e00005000076a200000000ed9962ad7a000003825ad7a000003820157a00000c9e0016b000ed9ae
noncomputable def c4138trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 721554506626) c4138trll c4138trlr
noncomputable def c4138trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2d6e3b671fd62ad6e3b671fd60016e3b671fd60000e3b671fd6000ae3b671fd60156e3b671fd65ad7a000edece02d7a000edece2ad7a000edece2ad7a01db3bc60157a01db3bc602d7a01db3bc65ad7a01db3bc6000a83b671fd6
noncomputable def c4138trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2ad6b3b671aaf5ad6b3b671aaf0156b3b671aaf000ab3b671aaf0016b3b671aaf02d6b3b671aaf000053b671aaf000003b671a97000003b671aaf2ad6b000076ea0156b000076ea02d6b000076ea5ad6b000076ea0000b3b671aaf
noncomputable def c4138trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1598063838175190) c4138trrl c4138trrr
noncomputable def c4138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1623528782790) c4138trl c4138trr
noncomputable def c4138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 753626023163369) c4138tl c4138tr
noncomputable def c4138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x6ce3501db33b671000ed0000700000), (unpackWindows 9 4 5 0x5ad6b2ad6b02d6b0156b0016b000ab0000b0000500000), c4138t⟩
theorem c4138tlll_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138tlll.values = true := by
  decide +kernel
theorem c4138tllr_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138tllr.values = true := by
  decide +kernel
theorem c4138tll_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1559104273756) c4138tlll c4138tllr (by decide +kernel) c4138tlll_closed c4138tllr_closed
theorem c4138tlrl_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138tlrl.values = true := by
  decide +kernel
theorem c4138tlrr_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138tlrr.values = true := by
  decide +kernel
theorem c4138tlr_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1598049987803309) c4138tlrl c4138tlrr (by decide +kernel) c4138tlrl_closed c4138tlrr_closed
theorem c4138tl_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23550302297468) c4138tll c4138tlr (by decide +kernel) c4138tll_closed c4138tlr_closed
theorem c4138trll_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138trll.values = true := by
  decide +kernel
theorem c4138trlr_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138trlr.values = true := by
  decide +kernel
theorem c4138trl_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 721554506626) c4138trll c4138trlr (by decide +kernel) c4138trll_closed c4138trlr_closed
theorem c4138trrl_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138trrl.values = true := by
  decide +kernel
theorem c4138trrr_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138trrr.values = true := by
  decide +kernel
theorem c4138trr_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1598063838175190) c4138trrl c4138trrr (by decide +kernel) c4138trrl_closed c4138trrr_closed
theorem c4138tr_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1623528782790) c4138trl c4138trr (by decide +kernel) c4138trl_closed c4138trr_closed
theorem c4138t_closed : every (GhostNGram.checkLocal c4138M c4138S 3) c4138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 753626023163369) c4138tl c4138tr (by decide +kernel) c4138tl_closed c4138tr_closed
noncomputable def c4138 : VerifiedNonhalting4 := ⟨c4138M,
  GhostNGram.check_neverHalts c4138M c4138S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4138t_closed)⟩
noncomputable def c4139M : Machine 4 := unpackMachine4 21817436477
noncomputable def c4139tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x59401e064005dfd50d25bc00163ceef00058f00175cd4340000000c0001400080c0051d148b00177cd434
noncomputable def c4139tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xa6ddf3a9f29b75cea7cfedd73a9f29b47c6674b7fc7589b05a73de26cb7fcf789b3fb47c6674
noncomputable def c4139tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 24278557292) c4139tlll c4139tllr
noncomputable def c4139tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x59403ef810051d9952401756e951005ddba544003334501b7b007839000000c50100044b1404003d34501
noncomputable def c4139tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x5cf7f6969b47e7b99fed1f9ee66dff37ed89169c5db626dff176d89169cdfb6240171d7395
noncomputable def c4139tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 197233209217) c4139tlrl c4139tlrr
noncomputable def c4139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 273661356668) c4139tll c4139tlr
noncomputable def c4139trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f58000702a6dcf7cff7fb73df3fd1480001c0a9b71d73edfedd5bfea69b776ffa9fedddbfea7fb71d73ed
noncomputable def c4139trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xb7b1f1d6fbbbc01f15a1651f1d6f854801d9469600003c7bb80000f1e005007448a5bc01f15a
noncomputable def c4139trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 7621398) c4139trll c4139trlr
noncomputable def c4139trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xfe2d737f7bf887c5dd6a62d737f7adab3ddbce154c756f3adab1d5bce154cf76f3a9887c5dd6
noncomputable def c4139trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xb7fdf3dededff5cf7b7169df3dedc0037f4d17fe2df37f785533ddbf6000d73345c5a75cf7b7
noncomputable def c4139trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178433875934) c4139trrl c4139trrr
noncomputable def c4139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 195823794630) c4139trl c4139trr
noncomputable def c4139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 179169591209) c4139tl c4139tr
noncomputable def c4139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 6 0xdfdcf7c75df3d731f11d1007000), (unpackWindows 10 2 6 0xb7fb7beef96ffeda6d169165005000), c4139t⟩
theorem c4139tlll_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tlll.values = true := by
  decide +kernel
theorem c4139tllr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tllr.values = true := by
  decide +kernel
theorem c4139tll_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 24278557292) c4139tlll c4139tllr (by decide +kernel) c4139tlll_closed c4139tllr_closed
theorem c4139tlrl_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tlrl.values = true := by
  decide +kernel
theorem c4139tlrr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tlrr.values = true := by
  decide +kernel
theorem c4139tlr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 197233209217) c4139tlrl c4139tlrr (by decide +kernel) c4139tlrl_closed c4139tlrr_closed
theorem c4139tl_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 273661356668) c4139tll c4139tlr (by decide +kernel) c4139tll_closed c4139tlr_closed
theorem c4139trll_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139trll.values = true := by
  decide +kernel
theorem c4139trlr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139trlr.values = true := by
  decide +kernel
theorem c4139trl_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 7621398) c4139trll c4139trlr (by decide +kernel) c4139trll_closed c4139trlr_closed
theorem c4139trrl_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139trrl.values = true := by
  decide +kernel
theorem c4139trrr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139trrr.values = true := by
  decide +kernel
theorem c4139trr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178433875934) c4139trrl c4139trrr (by decide +kernel) c4139trrl_closed c4139trrr_closed
theorem c4139tr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 195823794630) c4139trl c4139trr (by decide +kernel) c4139trl_closed c4139trr_closed
theorem c4139t_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 179169591209) c4139tl c4139tr (by decide +kernel) c4139tl_closed c4139tr_closed
noncomputable def c4139 : VerifiedNonhalting4 := ⟨c4139M,
  GhostNGram.check_neverHalts c4139M c4139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4139t_closed)⟩
noncomputable def c4140M : Machine 4 := unpackMachine4 23097436477
noncomputable def c4140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280f55d901500000e080001db1281000a76c5eb405580155d92ad60002d500558007b5400000000600002800040c000a03b6d100000003281
noncomputable def c4140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab580076da0000d8be65c00280076a2015603b62b805b0007ab6000117cce0800000ed8960000739ce080004ce73820000f99ce08abb0000a9e
noncomputable def c4140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1562025919362) c4140tl c4140tr
noncomputable def c4140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45f33b62d8bc076be6799ce739c0038000), (unpackWindows 4 3 5 0x2ad602ac0028000), c4140t⟩
theorem c4140tl_closed : every (GhostNGram.checkLocal c4140M c4140S 2) c4140tl.values = true := by
  decide +kernel
theorem c4140tr_closed : every (GhostNGram.checkLocal c4140M c4140S 2) c4140tr.values = true := by
  decide +kernel
theorem c4140t_closed : every (GhostNGram.checkLocal c4140M c4140S 2) c4140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1562025919362) c4140tl c4140tr (by decide +kernel) c4140tl_closed c4140tr_closed
noncomputable def c4140 : VerifiedNonhalting4 := ⟨c4140M,
  GhostNGram.check_neverHalts c4140M c4140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4140t_closed)⟩
noncomputable def c4141M : Machine 4 := unpackMachine4 127684477
noncomputable def c4141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fe030c03e33c83f203fb03203c403203300300030c0c0f300f2
noncomputable def c4141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4141t⟩
theorem c4141t_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141t.values = true := by
  decide +kernel
noncomputable def c4141 : VerifiedNonhalting4 := ⟨c4141M,
  GhostNGram.check_neverHalts c4141M c4141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4141t_closed)⟩
noncomputable def c4142M : Machine 4 := unpackMachine4 191692477
noncomputable def c4142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c400d03340cc00c000c30303cc
noncomputable def c4142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030c3f2c0c80f233c803e
noncomputable def c4142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4142tl c4142tr
noncomputable def c4142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4142t⟩
theorem c4142tl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tl.values = true := by
  decide +kernel
theorem c4142tr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tr.values = true := by
  decide +kernel
theorem c4142t_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4142tl c4142tr (by decide +kernel) c4142tl_closed c4142tr_closed
noncomputable def c4142 : VerifiedNonhalting4 := ⟨c4142M,
  GhostNGram.check_neverHalts c4142M c4142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4142t_closed)⟩
noncomputable def c4143M : Machine 4 := unpackMachine4 191700477
noncomputable def c4143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c30f3703233c80f10034c0c00c0c3000c40cd
noncomputable def c4143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4143t⟩
theorem c4143t_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143t.values = true := by
  decide +kernel
noncomputable def c4143 : VerifiedNonhalting4 := ⟨c4143M,
  GhostNGram.check_neverHalts c4143M c4143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4143t_closed)⟩
noncomputable def c4144M : Machine 4 := unpackMachine4 191708477
noncomputable def c4144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fe030c03e33c83f203fb0320f34032003403030300f103340f2
noncomputable def c4144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4144t⟩
theorem c4144t_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144t.values = true := by
  decide +kernel
noncomputable def c4144 : VerifiedNonhalting4 := ⟨c4144M,
  GhostNGram.check_neverHalts c4144M c4144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4144t_closed)⟩
noncomputable def c4145M : Machine 4 := unpackMachine4 191732477
noncomputable def c4145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33fc83fe33cb332c3cb3f20f340f10334c0c00c03303c33032
noncomputable def c4145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4145t⟩
theorem c4145t_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145t.values = true := by
  decide +kernel
noncomputable def c4145 : VerifiedNonhalting4 := ⟨c4145M,
  GhostNGram.check_neverHalts c4145M c4145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4145t_closed)⟩
noncomputable def c4146M : Machine 4 := unpackMachine4 191740477
noncomputable def c4146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c30f3703233c833103c4ff000c0cf030300cd
noncomputable def c4146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4146t⟩
theorem c4146t_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146t.values = true := by
  decide +kernel
noncomputable def c4146 : VerifiedNonhalting4 := ⟨c4146M,
  GhostNGram.check_neverHalts c4146M c4146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4146t_closed)⟩
noncomputable def c4147M : Machine 4 := unpackMachine4 191748477
noncomputable def c4147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83cdc0c80f100c0c0c3c300cd
noncomputable def c4147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff20ff83f203cb0f233cb3f2
noncomputable def c4147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4147tl c4147tr
noncomputable def c4147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4147t⟩
theorem c4147tl_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tl.values = true := by
  decide +kernel
theorem c4147tr_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tr.values = true := by
  decide +kernel
theorem c4147t_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4147tl c4147tr (by decide +kernel) c4147tl_closed c4147tr_closed
noncomputable def c4147 : VerifiedNonhalting4 := ⟨c4147M,
  GhostNGram.check_neverHalts c4147M c4147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4147t_closed)⟩
noncomputable def c4148M : Machine 4 := unpackMachine4 191756477
noncomputable def c4148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3343cdc0343f1cfc40cd03c4fccc0c4c0c00c0c3033330f1
noncomputable def c4148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330f3033c0c3c3300c3fecffb03ec0c8cf2c3f8303
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4148t⟩
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tl.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tr.values = true := by
  decide +kernel
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 191772477
noncomputable def c4149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff70f1c0f40fd3330fcc00c0c3030300f1
noncomputable def c4149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3c3f83fec0c8cf2c0fb3fe
noncomputable def c4149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c4149tl c4149tr
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4149t⟩
theorem c4149tl_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tl.values = true := by
  decide +kernel
theorem c4149tr_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tr.values = true := by
  decide +kernel
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c4149tl c4149tr (by decide +kernel) c4149tl_closed c4149tr_closed
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 191780477
noncomputable def c4150t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30c3c803fe00ff4f0fdfc3f4c032fc0f400f13c0f4300c000c3f030fc0c430fd
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4150t⟩
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 2) c4150t.values = true := by
  decide +kernel
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 191812477
noncomputable def c4151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4fcc03c43f13fc0c0c00c0cf00fc0ccc
noncomputable def c4151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c3fecff8cc333cb03e0ff73fdc0cb0fe
noncomputable def c4151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4151tl c4151tr
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4151t⟩
theorem c4151tl_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tl.values = true := by
  decide +kernel
theorem c4151tr_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tr.values = true := by
  decide +kernel
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4151tl c4151tr (by decide +kernel) c4151tl_closed c4151tr_closed
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 191828477
noncomputable def c4152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccf20fc83fe03f43fd00c0c0c03c7032
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4152t⟩
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152t.values = true := by
  decide +kernel
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 191836477
noncomputable def c4153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0c8cf20ff80fd00c0c0c03c43fd
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4153t⟩
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153t.values = true := by
  decide +kernel
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 255684477
noncomputable def c4154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb03200c0c0c03c4cf2
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4154t⟩
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154t.values = true := by
  decide +kernel
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 7999684477
noncomputable def c4155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf3fc8cf2cfc83feccc80f1c0c8c0c00c03303c330f2
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4155t⟩
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155t.values = true := by
  decide +kernel
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 447684477
noncomputable def c4156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0f3f2c3c8cf23fc80f1c0c8c0c00c03303c33332
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4156t⟩
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156t.values = true := by
  decide +kernel
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 511692477
noncomputable def c4157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fe030c03ec0c8cf203f80f10f30331303003033c0ff003303cd
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4157t⟩
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157t.values = true := by
  decide +kernel
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 511700477
noncomputable def c4158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333c83fe0f3400d03370320cc4c0c00c4cf000c0c303fc00f1
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4158t⟩
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158t.values = true := by
  decide +kernel
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 511708477
noncomputable def c4159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c3c0c8cf203f833103c4ff000c0cf030303cd
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4159t⟩
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  decide +kernel
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 511732477
noncomputable def c4160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0c0cc4ff000c033033c0c0c
noncomputable def c4160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff20ff8cf2c0cb332c3cb3f2
noncomputable def c4160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4160tl c4160tr
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4160t⟩
theorem c4160tl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tl.values = true := by
  decide +kernel
theorem c4160tr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tr.values = true := by
  decide +kernel
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4160tl c4160tr (by decide +kernel) c4160tl_closed c4160tr_closed
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 511740477
noncomputable def c4161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0f0c3cdc0c8cf2303033100c0cf03fc00f1
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4161t⟩
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161t.values = true := by
  decide +kernel
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 511748477
noncomputable def c4162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c4162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfc8ff20ff8cf2ccc80f2c3c83f2
noncomputable def c4162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4162tl c4162tr
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4162t⟩
theorem c4162tl_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162tl.values = true := by
  decide +kernel
theorem c4162tr_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162tr.values = true := by
  decide +kernel
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4162tl c4162tr (by decide +kernel) c4162tl_closed c4162tr_closed
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 511756477
noncomputable def c4163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c4163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff20ff8303c3c8cf20f37032cccb3f2
noncomputable def c4163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4163tl c4163tr
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4163t⟩
theorem c4163tl_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tl.values = true := by
  decide +kernel
theorem c4163tr_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tr.values = true := by
  decide +kernel
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4163tl c4163tr (by decide +kernel) c4163tl_closed c4163tr_closed
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 511772477
noncomputable def c4164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f3033103c4c0c00c0cf03fc0ccc
noncomputable def c4164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff8cc30f0f0fec0c8cf2c0f83fe
noncomputable def c4164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4164tl c4164tr
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4164t⟩
theorem c4164tl_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tl.values = true := by
  decide +kernel
theorem c4164tr_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tr.values = true := by
  decide +kernel
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4164tl c4164tr (by decide +kernel) c4164tl_closed c4164tr_closed
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 511780477
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f40f31003c7f03d0ffc0300c000c3f0300cfc3f031
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cc0320c3c803fe0fff4fffd3cff7f3fd03ff7fffd
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 511812477
noncomputable def c4166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf43fd03c4fcc0cc43f13c30ff03030cf000c00f00fc0ccc
noncomputable def c4166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0f3fec3f83fe330cff2c0f8cf2cccb0f2cfcb33e
noncomputable def c4166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4166tl c4166tr
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4166t⟩
theorem c4166tl_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tl.values = true := by
  decide +kernel
theorem c4166tr_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tr.values = true := by
  decide +kernel
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4166tl c4166tr (by decide +kernel) c4166tl_closed c4166tr_closed
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 511820477
noncomputable def c4167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdc0c83f10cc40f10cf4f0c3330ff000c0cf03030fcc
noncomputable def c4167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc30ffb3fe330f03eccfb3f2c3c8cf23fcb0fe
noncomputable def c4167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4167tl c4167tr
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4167t⟩
theorem c4167tl_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tl.values = true := by
  decide +kernel
theorem c4167tr_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tr.values = true := by
  decide +kernel
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4167tl c4167tr (by decide +kernel) c4167tl_closed c4167tr_closed
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 511828477
noncomputable def c4168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c3c0c8cf20fc833103c4ff000c0cf030303fd
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4168t⟩
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168t.values = true := by
  decide +kernel
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
noncomputable def c4169M : Machine 4 := unpackMachine4 511836477
noncomputable def c4169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0f0c3fdc0c8cf2303033100c0cf03fc00f1
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4169t⟩
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169t.values = true := by
  decide +kernel
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 575684477
noncomputable def c4170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33fc83fe0fcb0f233cb3f2cccb0320cc8f0c00c0c0c03c40f2
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4170t⟩
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170t.values = true := by
  decide +kernel
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 639684477
noncomputable def c4171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c30ffb3f23fc8003c3cb032ccc8f0c00c0c0c03c4cf2
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4171t⟩
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171t.values = true := by
  decide +kernel
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 8447684477
noncomputable def c4172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c0330303030c
noncomputable def c4172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cb332ff300f1c0c80f2
noncomputable def c4172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4172tll c4172tlr
noncomputable def c4172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffec3f83fecffb03ecfc8ff2ffcb33e
noncomputable def c4172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff333cfcf30fcfff3
noncomputable def c4172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c4172trl c4172trr
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4172t⟩
theorem c4172tll_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tll.values = true := by
  decide +kernel
theorem c4172tlr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tlr.values = true := by
  decide +kernel
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4172tll c4172tlr (by decide +kernel) c4172tll_closed c4172tlr_closed
theorem c4172trl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172trl.values = true := by
  decide +kernel
theorem c4172trr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172trr.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c4172trl c4172trr (by decide +kernel) c4172trl_closed c4172trr_closed
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
noncomputable def c4173M : Machine 4 := unpackMachine4 21247684477
noncomputable def c4173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf20fc7fcc03c70320f30cccf330c0c00c03f0f030fcc
noncomputable def c4173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffffffcc3f33fcc3ff33ccffefff83fe03fb0fecffbcf3
noncomputable def c4173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4173tl c4173tr
noncomputable def c4173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4173t⟩
theorem c4173tl_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tl.values = true := by
  decide +kernel
theorem c4173tr_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tr.values = true := by
  decide +kernel
theorem c4173t_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4173tl c4173tr (by decide +kernel) c4173tl_closed c4173tr_closed
noncomputable def c4173 : VerifiedNonhalting4 := ⟨c4173M,
  GhostNGram.check_neverHalts c4173M c4173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4173t_closed)⟩
noncomputable def c4174M : Machine 4 := unpackMachine4 831700477
noncomputable def c4174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cd0cf3733cd3033400cdc0337c0cd0003400f1c03c4300c000c03030000c7000d
noncomputable def c4174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3f0ffb03fe30ffb30f2300c830f200ff80ff3
noncomputable def c4174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c4174tl c4174tr
noncomputable def c4174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4174t⟩
theorem c4174tl_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174tl.values = true := by
  decide +kernel
theorem c4174tr_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174tr.values = true := by
  decide +kernel
theorem c4174t_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c4174tl c4174tr (by decide +kernel) c4174tl_closed c4174tr_closed
noncomputable def c4174 : VerifiedNonhalting4 := ⟨c4174M,
  GhostNGram.check_neverHalts c4174M c4174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4174t_closed)⟩
noncomputable def c4175M : Machine 4 := unpackMachine4 831732477
noncomputable def c4175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f303c8cf20fc8ccd3f3430c00c0c0c03c7032
noncomputable def c4175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4175t⟩
theorem c4175t_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175t.values = true := by
  decide +kernel
noncomputable def c4175 : VerifiedNonhalting4 := ⟨c4175M,
  GhostNGram.check_neverHalts c4175M c4175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4175t_closed)⟩
noncomputable def c4176M : Machine 4 := unpackMachine4 831740477
noncomputable def c4176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c34f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c4176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcccf2cfc8ff2c0cb33233343cd3f370f2
noncomputable def c4176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4176tl c4176tr
noncomputable def c4176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4176t⟩
theorem c4176tl_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176tl.values = true := by
  decide +kernel
theorem c4176tr_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176tr.values = true := by
  decide +kernel
theorem c4176t_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4176tl c4176tr (by decide +kernel) c4176tl_closed c4176tr_closed
noncomputable def c4176 : VerifiedNonhalting4 := ⟨c4176M,
  GhostNGram.check_neverHalts c4176M c4176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4176t_closed)⟩
noncomputable def c4177M : Machine 4 := unpackMachine4 831748477
noncomputable def c4177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c34ccd3f340f100c0c0c3c30c0d
noncomputable def c4177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cf83fe03ccff2c3c8cf2cfc803e
noncomputable def c4177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4177tl c4177tr
noncomputable def c4177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4177t⟩
theorem c4177tl_closed : every (GhostNGram.checkLocal c4177M c4177S 1) c4177tl.values = true := by
  decide +kernel
theorem c4177tr_closed : every (GhostNGram.checkLocal c4177M c4177S 1) c4177tr.values = true := by
  decide +kernel
theorem c4177t_closed : every (GhostNGram.checkLocal c4177M c4177S 1) c4177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4177tl c4177tr (by decide +kernel) c4177tl_closed c4177tr_closed
noncomputable def c4177 : VerifiedNonhalting4 := ⟨c4177M,
  GhostNGram.check_neverHalts c4177M c4177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4177t_closed)⟩
noncomputable def c4178M : Machine 4 := unpackMachine4 831780477
noncomputable def c4178t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe03fccc032fc3f433fd0c3c800f1fc0f4300c000c3f030fc0c4f0fd
noncomputable def c4178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4178t⟩
theorem c4178t_closed : every (GhostNGram.checkLocal c4178M c4178S 2) c4178t.values = true := by
  decide +kernel
noncomputable def c4178 : VerifiedNonhalting4 := ⟨c4178M,
  GhostNGram.check_neverHalts c4178M c4178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4178t_closed)⟩
noncomputable def c4179M : Machine 4 := unpackMachine4 831812477
noncomputable def c4179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcf03233c80fe03c4cfd00c0c0c0f30ffd
noncomputable def c4179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4179t⟩
theorem c4179t_closed : every (GhostNGram.checkLocal c4179M c4179S 1) c4179t.values = true := by
  decide +kernel
noncomputable def c4179 : VerifiedNonhalting4 := ⟨c4179M,
  GhostNGram.check_neverHalts c4179M c4179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4179t_closed)⟩
noncomputable def c4180M : Machine 4 := unpackMachine4 831820477
noncomputable def c4180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3f300f100c0c0c33303f1
noncomputable def c4180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe33cc3f3c0fb0fefff703233c83fe
noncomputable def c4180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4180tl c4180tr
noncomputable def c4180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4180t⟩
theorem c4180tl_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180tl.values = true := by
  decide +kernel
theorem c4180tr_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180tr.values = true := by
  decide +kernel
theorem c4180t_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4180tl c4180tr (by decide +kernel) c4180tl_closed c4180tr_closed
noncomputable def c4180 : VerifiedNonhalting4 := ⟨c4180M,
  GhostNGram.check_neverHalts c4180M c4180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4180t_closed)⟩
noncomputable def c4181M : Machine 4 := unpackMachine4 831828477
noncomputable def c4181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c8cf20ff8cfd00c0c0c03c4ffd
noncomputable def c4181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4181t⟩
theorem c4181t_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181t.values = true := by
  decide +kernel
noncomputable def c4181 : VerifiedNonhalting4 := ⟨c4181M,
  GhostNGram.check_neverHalts c4181M c4181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4181t_closed)⟩
noncomputable def c4182M : Machine 4 := unpackMachine4 8575684477
noncomputable def c4182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0fcccfecfc8ff20ffb0f2c0cb3323c300300cc0c0c03c4cf2
noncomputable def c4182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4182t⟩
theorem c4182t_closed : every (GhostNGram.checkLocal c4182M c4182S 1) c4182t.values = true := by
  decide +kernel
noncomputable def c4182 : VerifiedNonhalting4 := ⟨c4182M,
  GhostNGram.check_neverHalts c4182M c4182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4182t_closed)⟩
noncomputable def c4183M : Machine 4 := unpackMachine4 21375684477
noncomputable def c4183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f8cf20fc7032c0f83cc3f30c0c00c03f033300f1
noncomputable def c4183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fccff333fcffefff83fe33fbcfecff8cf3
noncomputable def c4183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4183tl c4183tr
noncomputable def c4183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4183t⟩
theorem c4183tl_closed : every (GhostNGram.checkLocal c4183M c4183S 1) c4183tl.values = true := by
  decide +kernel
theorem c4183tr_closed : every (GhostNGram.checkLocal c4183M c4183S 1) c4183tr.values = true := by
  decide +kernel
theorem c4183t_closed : every (GhostNGram.checkLocal c4183M c4183S 1) c4183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4183tl c4183tr (by decide +kernel) c4183tl_closed c4183tr_closed
noncomputable def c4183 : VerifiedNonhalting4 := ⟨c4183M,
  GhostNGram.check_neverHalts c4183M c4183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4183t_closed)⟩
noncomputable def c4184M : Machine 4 := unpackMachine4 8639684477
noncomputable def c4184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fc83fe0fcf03203c830c00c0c0c03c4cf2
noncomputable def c4184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4184t⟩
theorem c4184t_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184t.values = true := by
  decide +kernel
noncomputable def c4184 : VerifiedNonhalting4 := ⟨c4184M,
  GhostNGram.check_neverHalts c4184M c4184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4184t_closed)⟩
noncomputable def c4185M : Machine 4 := unpackMachine4 21439684477
noncomputable def c4185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff83f303c703200c0c0c0f30cf2
noncomputable def c4185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4185t⟩
theorem c4185t_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185t.values = true := by
  decide +kernel
noncomputable def c4185 : VerifiedNonhalting4 := ⟨c4185M,
  GhostNGram.check_neverHalts c4185M c4185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4185t_closed)⟩
noncomputable def c4186M : Machine 4 := unpackMachine4 1087684477
noncomputable def c4186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323f300f10fc4ccc00c03f030303cc
noncomputable def c4186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fec0f80fec3fb3fe
noncomputable def c4186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4186tl c4186tr
noncomputable def c4186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4186t⟩
theorem c4186tl_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186tl.values = true := by
  decide +kernel
theorem c4186tr_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186tr.values = true := by
  decide +kernel
theorem c4186t_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4186tl c4186tr (by decide +kernel) c4186tl_closed c4186tr_closed
noncomputable def c4186 : VerifiedNonhalting4 := ⟨c4186M,
  GhostNGram.check_neverHalts c4186M c4186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4186t_closed)⟩
noncomputable def c4187M : Machine 4 := unpackMachine4 1151692477
noncomputable def c4187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80f10fc43cd33303cc00c0c0c0330fcc
noncomputable def c4187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f333cc3f3c3f83fe00fb03e03fb3fe
noncomputable def c4187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4187tl c4187tr
noncomputable def c4187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4187t⟩
theorem c4187tl_closed : every (GhostNGram.checkLocal c4187M c4187S 1) c4187tl.values = true := by
  decide +kernel
theorem c4187tr_closed : every (GhostNGram.checkLocal c4187M c4187S 1) c4187tr.values = true := by
  decide +kernel
theorem c4187t_closed : every (GhostNGram.checkLocal c4187M c4187S 1) c4187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4187tl c4187tr (by decide +kernel) c4187tl_closed c4187tr_closed
noncomputable def c4187 : VerifiedNonhalting4 := ⟨c4187M,
  GhostNGram.check_neverHalts c4187M c4187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4187t_closed)⟩
noncomputable def c4188M : Machine 4 := unpackMachine4 1151700477
noncomputable def c4188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f10fc400d3330fcc00c0c303030031
noncomputable def c4188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fec0c8cf2c0f83fe
noncomputable def c4188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4188tl c4188tr
noncomputable def c4188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4188t⟩
theorem c4188tl_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188tl.values = true := by
  decide +kernel
theorem c4188tr_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188tr.values = true := by
  decide +kernel
theorem c4188t_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4188tl c4188tr (by decide +kernel) c4188tl_closed c4188tr_closed
noncomputable def c4188 : VerifiedNonhalting4 := ⟨c4188M,
  GhostNGram.check_neverHalts c4188M c4188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4188t_closed)⟩
noncomputable def c4189M : Machine 4 := unpackMachine4 1151708477
noncomputable def c4189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83f10f34fcc00c0c0c33300f1
noncomputable def c4189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fec0f80fec3fb3fe
noncomputable def c4189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4189tl c4189tr
noncomputable def c4189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4189t⟩
theorem c4189tl_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tl.values = true := by
  decide +kernel
theorem c4189tr_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tr.values = true := by
  decide +kernel
theorem c4189t_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4189tl c4189tr (by decide +kernel) c4189tl_closed c4189tr_closed
noncomputable def c4189 : VerifiedNonhalting4 := ⟨c4189M,
  GhostNGram.check_neverHalts c4189M c4189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4189t_closed)⟩
noncomputable def c4190M : Machine 4 := unpackMachine4 1151732477
noncomputable def c4190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc80f10fc43cd3c30ccc00c03303030fcc
noncomputable def c4190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3fecff8cf3c0fb33e33cb3f23fcb0fe
noncomputable def c4190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4190tl c4190tr
noncomputable def c4190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4190t⟩
theorem c4190tl_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tl.values = true := by
  decide +kernel
theorem c4190tr_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tr.values = true := by
  decide +kernel
theorem c4190t_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4190tl c4190tr (by decide +kernel) c4190tl_closed c4190tr_closed
noncomputable def c4190 : VerifiedNonhalting4 := ⟨c4190M,
  GhostNGram.check_neverHalts c4190M c4190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4190t_closed)⟩
noncomputable def c4191M : Machine 4 := unpackMachine4 1151740477
noncomputable def c4191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f3033103c4c0c00c0cf03fc0ccc
noncomputable def c4191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fec0c8cf2c0f83fe
noncomputable def c4191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4191tl c4191tr
noncomputable def c4191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4191t⟩
theorem c4191tl_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191tl.values = true := by
  decide +kernel
theorem c4191tr_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191tr.values = true := by
  decide +kernel
theorem c4191t_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4191tl c4191tr (by decide +kernel) c4191tl_closed c4191tr_closed
noncomputable def c4191 : VerifiedNonhalting4 := ⟨c4191M,
  GhostNGram.check_neverHalts c4191M c4191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4191t_closed)⟩
noncomputable def c4192M : Machine 4 := unpackMachine4 1151748477
noncomputable def c4192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc80f20f370320cc8fcc03c4f0c00c0c0c33303f1
noncomputable def c4192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30ffb3fe33cf03eccfb3f233c83f23fcb0fe
noncomputable def c4192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4192tl c4192tr
noncomputable def c4192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4192t⟩
theorem c4192tl_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192tl.values = true := by
  decide +kernel
theorem c4192tr_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192tr.values = true := by
  decide +kernel
theorem c4192t_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4192tl c4192tr (by decide +kernel) c4192tl_closed c4192tr_closed
noncomputable def c4192 : VerifiedNonhalting4 := ⟨c4192M,
  GhostNGram.check_neverHalts c4192M c4192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4192t_closed)⟩
noncomputable def c4193M : Machine 4 := unpackMachine4 1151756477
noncomputable def c4193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c83f10f370323330fcc00c0c0c3c300f1
noncomputable def c4193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcf3fe0ccccf3ccfb0fecfc8ff2c0f83fe
noncomputable def c4193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4193tl c4193tr
noncomputable def c4193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4193t⟩
theorem c4193tl_closed : every (GhostNGram.checkLocal c4193M c4193S 1) c4193tl.values = true := by
  decide +kernel
theorem c4193tr_closed : every (GhostNGram.checkLocal c4193M c4193S 1) c4193tr.values = true := by
  decide +kernel
theorem c4193t_closed : every (GhostNGram.checkLocal c4193M c4193S 1) c4193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4193tl c4193tr (by decide +kernel) c4193tl_closed c4193tr_closed
noncomputable def c4193 : VerifiedNonhalting4 := ⟨c4193M,
  GhostNGram.check_neverHalts c4193M c4193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4193t_closed)⟩
noncomputable def c4194M : Machine 4 := unpackMachine4 1151772477
noncomputable def c4194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecffb0320fc43fd3f300303030ccc03c4cf2
noncomputable def c4194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4194t⟩
theorem c4194t_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194t.values = true := by
  decide +kernel
noncomputable def c4194 : VerifiedNonhalting4 := ⟨c4194M,
  GhostNGram.check_neverHalts c4194M c4194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4194t_closed)⟩
noncomputable def c4195M : Machine 4 := unpackMachine4 1151780477
noncomputable def c4195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff4f0fd03fc7f03dfc3f43fccfc0c4300c000c3f0300cf3000f1
noncomputable def c4195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcccffe00ff8c3fe0cfccc0320c3c8fffd03ff43ffdffff4c0fe
noncomputable def c4195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c4195tl c4195tr
noncomputable def c4195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4195t⟩
theorem c4195tl_closed : every (GhostNGram.checkLocal c4195M c4195S 2) c4195tl.values = true := by
  decide +kernel
theorem c4195tr_closed : every (GhostNGram.checkLocal c4195M c4195S 2) c4195tr.values = true := by
  decide +kernel
theorem c4195t_closed : every (GhostNGram.checkLocal c4195M c4195S 2) c4195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c4195tl c4195tr (by decide +kernel) c4195tl_closed c4195tr_closed
noncomputable def c4195 : VerifiedNonhalting4 := ⟨c4195M,
  GhostNGram.check_neverHalts c4195M c4195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4195t_closed)⟩
noncomputable def c4196M : Machine 4 := unpackMachine4 1151812477
noncomputable def c4196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc4ccc00c03f03030fcc
noncomputable def c4196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe33cb03ec3fb3fe
noncomputable def c4196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4196tl c4196tr
noncomputable def c4196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4196t⟩
theorem c4196tl_closed : every (GhostNGram.checkLocal c4196M c4196S 1) c4196tl.values = true := by
  decide +kernel
theorem c4196tr_closed : every (GhostNGram.checkLocal c4196M c4196S 1) c4196tr.values = true := by
  decide +kernel
theorem c4196t_closed : every (GhostNGram.checkLocal c4196M c4196S 1) c4196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4196tl c4196tr (by decide +kernel) c4196tl_closed c4196tr_closed
noncomputable def c4196 : VerifiedNonhalting4 := ⟨c4196M,
  GhostNGram.check_neverHalts c4196M c4196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4196t_closed)⟩
noncomputable def c4197M : Machine 4 := unpackMachine4 1151820477
noncomputable def c4197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecffb0320fc43fd3f300303030ccc03c4cf2
noncomputable def c4197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4197t⟩
theorem c4197t_closed : every (GhostNGram.checkLocal c4197M c4197S 1) c4197t.values = true := by
  decide +kernel
noncomputable def c4197 : VerifiedNonhalting4 := ⟨c4197M,
  GhostNGram.check_neverHalts c4197M c4197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4197t_closed)⟩
noncomputable def c4198M : Machine 4 := unpackMachine4 1151828477
noncomputable def c4198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83f10ff4fcc00c0c0c33300f1
noncomputable def c4198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c4198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4198tl c4198tr
noncomputable def c4198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4198t⟩
theorem c4198tl_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tl.values = true := by
  decide +kernel
theorem c4198tr_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tr.values = true := by
  decide +kernel
theorem c4198t_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4198tl c4198tr (by decide +kernel) c4198tl_closed c4198tr_closed
noncomputable def c4198 : VerifiedNonhalting4 := ⟨c4198M,
  GhostNGram.check_neverHalts c4198M c4198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4198t_closed)⟩
noncomputable def c4199M : Machine 4 := unpackMachine4 1151836477
noncomputable def c4199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecffb0320fc43fd3f300303030ccc03c4cf2
noncomputable def c4199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4199t⟩
theorem c4199t_closed : every (GhostNGram.checkLocal c4199M c4199S 1) c4199t.values = true := by
  decide +kernel
noncomputable def c4199 : VerifiedNonhalting4 := ⟨c4199M,
  GhostNGram.check_neverHalts c4199M c4199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4199t_closed)⟩
noncomputable def c4200M : Machine 4 := unpackMachine4 1215684477
noncomputable def c4200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20ffb03200c0c0c03c4cf2
noncomputable def c4200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4200t⟩
theorem c4200t_closed : every (GhostNGram.checkLocal c4200M c4200S 1) c4200t.values = true := by
  decide +kernel
noncomputable def c4200 : VerifiedNonhalting4 := ⟨c4200M,
  GhostNGram.check_neverHalts c4200M c4200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4200t_closed)⟩
noncomputable def c4201M : Machine 4 := unpackMachine4 1279684477
noncomputable def c4201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f333c83fe03c40303033032
noncomputable def c4201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4201t⟩
theorem c4201t_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201t.values = true := by
  decide +kernel
noncomputable def c4201 : VerifiedNonhalting4 := ⟨c4201M,
  GhostNGram.check_neverHalts c4201M c4201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4201t_closed)⟩
noncomputable def c4202M : Machine 4 := unpackMachine4 10371076477
noncomputable def c4202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f1003403100c0c3030300f1
noncomputable def c4202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3330c003c334032c0c80c3
noncomputable def c4202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4202tl c4202tr
noncomputable def c4202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c4202t⟩
theorem c4202tl_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tl.values = true := by
  decide +kernel
theorem c4202tr_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tr.values = true := by
  decide +kernel
theorem c4202t_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4202tl c4202tr (by decide +kernel) c4202tl_closed c4202tr_closed
noncomputable def c4202 : VerifiedNonhalting4 := ⟨c4202M,
  GhostNGram.check_neverHalts c4202M c4202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4202t_closed)⟩
noncomputable def c4203M : Machine 4 := unpackMachine4 23171076477
noncomputable def c4203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c700d033403100c0c3030300f1
noncomputable def c4203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c33f0ccc303cb0f2000c3c3
noncomputable def c4203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4203tl c4203tr
noncomputable def c4203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4203t⟩
theorem c4203tl_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203tl.values = true := by
  decide +kernel
theorem c4203tr_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203tr.values = true := by
  decide +kernel
theorem c4203t_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4203tl c4203tr (by decide +kernel) c4203tl_closed c4203tr_closed
noncomputable def c4203 : VerifiedNonhalting4 := ⟨c4203M,
  GhostNGram.check_neverHalts c4203M c4203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4203t_closed)⟩
noncomputable def c4204M : Machine 4 := unpackMachine4 131092477
noncomputable def c4204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f0f2330f03203370cdcccb00d3c300f13cc003030c0330303330d
noncomputable def c4204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4204t⟩
theorem c4204t_closed : every (GhostNGram.checkLocal c4204M c4204S 1) c4204t.values = true := by
  decide +kernel
noncomputable def c4204 : VerifiedNonhalting4 := ⟨c4204M,
  GhostNGram.check_neverHalts c4204M c4204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4204t_closed)⟩
noncomputable def c4205M : Machine 4 := unpackMachine4 5251108477
noncomputable def c4205tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114a529940550000382043401ba99400d0dd4a650010ea52994000000328185a4000dc54002800050c00000000602d22800018085a40000a040560000a1d
noncomputable def c4205tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x80dd9d5b00200052d9c002800762b0000ea6750c10b00009530000ea533a80005299403000a00532c810b006ecca002037533a80000299817
noncomputable def c4205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86592674) c4205tl c4205tr
noncomputable def c4205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x14a51d4a0dd4002801b80018000), (unpackWindows 5 3 5 0x21685a400400028000), c4205t⟩
theorem c4205tl_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tl.values = true := by
  decide +kernel
theorem c4205tr_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tr.values = true := by
  decide +kernel
theorem c4205t_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86592674) c4205tl c4205tr (by decide +kernel) c4205tl_closed c4205tr_closed
noncomputable def c4205 : VerifiedNonhalting4 := ⟨c4205M,
  GhostNGram.check_neverHalts c4205M c4205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4205t_closed)⟩
noncomputable def c4206M : Machine 4 := unpackMachine4 7811108477
noncomputable def c4206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cf3230cb332c3cb0cdc03730d3c300300cc0c0c03c7032
noncomputable def c4206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4206t⟩
theorem c4206t_closed : every (GhostNGram.checkLocal c4206M c4206S 1) c4206t.values = true := by
  decide +kernel
noncomputable def c4206 : VerifiedNonhalting4 := ⟨c4206M,
  GhostNGram.check_neverHalts c4206M c4206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4206t_closed)⟩
noncomputable def c4207M : Machine 4 := unpackMachine4 9091108477
noncomputable def c4207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f3430d003700dcc34f0c0cc4ff000c0cf030300f1
noncomputable def c4207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c0cfcfc80c3330f3323cc8c3200cb0320ccb0f2
noncomputable def c4207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4207tl c4207tr
noncomputable def c4207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4207t⟩
theorem c4207tl_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207tl.values = true := by
  decide +kernel
theorem c4207tr_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207tr.values = true := by
  decide +kernel
theorem c4207t_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4207tl c4207tr (by decide +kernel) c4207tl_closed c4207tr_closed
noncomputable def c4207 : VerifiedNonhalting4 := ⟨c4207M,
  GhostNGram.check_neverHalts c4207M c4207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4207t_closed)⟩
noncomputable def c4208M : Machine 4 := unpackMachine4 10371108477
noncomputable def c4208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830dcc370cd03c400d00c0c0c3c3300d
noncomputable def c4208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc33f0cf3230c8332cccb0f2
noncomputable def c4208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4208tl c4208tr
noncomputable def c4208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4208t⟩
theorem c4208tl_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tl.values = true := by
  decide +kernel
theorem c4208tr_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tr.values = true := by
  decide +kernel
theorem c4208t_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4208tl c4208tr (by decide +kernel) c4208tl_closed c4208tr_closed
noncomputable def c4208 : VerifiedNonhalting4 := ⟨c4208M,
  GhostNGram.check_neverHalts c4208M c4208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4208t_closed)⟩
noncomputable def c4209M : Machine 4 := unpackMachine4 11651108477
noncomputable def c4209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8303330f00d00c0c0c03c7032
noncomputable def c4209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4209t⟩
theorem c4209t_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209t.values = true := by
  decide +kernel
noncomputable def c4209 : VerifiedNonhalting4 := ⟨c4209M,
  GhostNGram.check_neverHalts c4209M c4209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4209t_closed)⟩
noncomputable def c4210M : Machine 4 := unpackMachine4 18051108477
noncomputable def c4210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0033cccbf3323c0c8c0320c0cbf032f003400f130034300c000c33030f00c7c0cd
noncomputable def c4210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcfffc3fc30ff3c3fc3cfffccfff03f3ccfc303f0c30ff0c33c0fc00ff
noncomputable def c4210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c4210tl c4210tr
noncomputable def c4210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c4210t⟩
theorem c4210tl_closed : every (GhostNGram.checkLocal c4210M c4210S 2) c4210tl.values = true := by
  decide +kernel
theorem c4210tr_closed : every (GhostNGram.checkLocal c4210M c4210S 2) c4210tr.values = true := by
  decide +kernel
theorem c4210t_closed : every (GhostNGram.checkLocal c4210M c4210S 2) c4210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c4210tl c4210tr (by decide +kernel) c4210tl_closed c4210tr_closed
noncomputable def c4210 : VerifiedNonhalting4 := ⟨c4210M,
  GhostNGram.check_neverHalts c4210M c4210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4210t_closed)⟩
noncomputable def c4211M : Machine 4 := unpackMachine4 23171108477
noncomputable def c4211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd00cb0cdcc340cd0f3400dc034f0c00c0c0c03c430d
noncomputable def c4211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c0ff030ccc30f0f0f20fcb33230c83323ccb3f2
noncomputable def c4211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4211tl c4211tr
noncomputable def c4211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4211t⟩
theorem c4211tl_closed : every (GhostNGram.checkLocal c4211M c4211S 1) c4211tl.values = true := by
  decide +kernel
theorem c4211tr_closed : every (GhostNGram.checkLocal c4211M c4211S 1) c4211tr.values = true := by
  decide +kernel
theorem c4211t_closed : every (GhostNGram.checkLocal c4211M c4211S 1) c4211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4211tl c4211tr (by decide +kernel) c4211tl_closed c4211tr_closed
noncomputable def c4211 : VerifiedNonhalting4 := ⟨c4211M,
  GhostNGram.check_neverHalts c4211M c4211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4211t_closed)⟩
noncomputable def c4212M : Machine 4 := unpackMachine4 131116477
noncomputable def c4212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3cc0cf03300f0cdc0c8303c0340f1c3c4c0c00c0c30c0c40cd
noncomputable def c4212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4212t⟩
theorem c4212t_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212t.values = true := by
  decide +kernel
noncomputable def c4212 : VerifiedNonhalting4 := ⟨c4212M,
  GhostNGram.check_neverHalts c4212M c4212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4212t_closed)⟩
noncomputable def c4213M : Machine 4 := unpackMachine4 10371148477
noncomputable def c4213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8c032cc0c80332300f4033d000c0300c003c40f3d
noncomputable def c4213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc0cf0333c03cf0ffc830c30c3c83cf20cfc80cc3
noncomputable def c4213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c4213tl c4213tr
noncomputable def c4213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c4213t⟩
theorem c4213tl_closed : every (GhostNGram.checkLocal c4213M c4213S 2) c4213tl.values = true := by
  decide +kernel
theorem c4213tr_closed : every (GhostNGram.checkLocal c4213M c4213S 2) c4213tr.values = true := by
  decide +kernel
theorem c4213t_closed : every (GhostNGram.checkLocal c4213M c4213S 2) c4213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c4213tl c4213tr (by decide +kernel) c4213tl_closed c4213tr_closed
noncomputable def c4213 : VerifiedNonhalting4 := ⟨c4213M,
  GhostNGram.check_neverHalts c4213M c4213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4213t_closed)⟩
noncomputable def c4214M : Machine 4 := unpackMachine4 11651148477
noncomputable def c4214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cf030c0f303330f03dc0c80f100c0c0cc3c4c32
noncomputable def c4214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4214t⟩
theorem c4214t_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214t.values = true := by
  decide +kernel
noncomputable def c4214 : VerifiedNonhalting4 := ⟨c4214M,
  GhostNGram.check_neverHalts c4214M c4214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4214t_closed)⟩
noncomputable def c4215M : Machine 4 := unpackMachine4 24451156477
noncomputable def c4215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030300f1
noncomputable def c4215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff3c3300ccc30f0cfc3
noncomputable def c4215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4215tl c4215tr
noncomputable def c4215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4215t⟩
theorem c4215tl_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tl.values = true := by
  decide +kernel
theorem c4215tr_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tr.values = true := by
  decide +kernel
theorem c4215t_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4215tl c4215tr (by decide +kernel) c4215tl_closed c4215tr_closed
noncomputable def c4215 : VerifiedNonhalting4 := ⟨c4215M,
  GhostNGram.check_neverHalts c4215M c4215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4215t_closed)⟩
noncomputable def c4216M : Machine 4 := unpackMachine4 5251188477
noncomputable def c4216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703d03f403100c0c3030300f1
noncomputable def c4216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccc333c83f2000c3c3
noncomputable def c4216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4216tl c4216tr
noncomputable def c4216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4216t⟩
theorem c4216tl_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tl.values = true := by
  decide +kernel
theorem c4216tr_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tr.values = true := by
  decide +kernel
theorem c4216t_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4216tl c4216tr (by decide +kernel) c4216tl_closed c4216tr_closed
noncomputable def c4216 : VerifiedNonhalting4 := ⟨c4216M,
  GhostNGram.check_neverHalts c4216M c4216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4216t_closed)⟩
noncomputable def c4217M : Machine 4 := unpackMachine4 7811188477
noncomputable def c4217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc0f733dc3f4f0c00c033030300f1
noncomputable def c4217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0f3f2cccb0f233c8ff2
noncomputable def c4217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4217tl c4217tr
noncomputable def c4217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4217t⟩
theorem c4217tl_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217tl.values = true := by
  decide +kernel
theorem c4217tr_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217tr.values = true := by
  decide +kernel
theorem c4217t_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4217tl c4217tr (by decide +kernel) c4217tl_closed c4217tr_closed
noncomputable def c4217 : VerifiedNonhalting4 := ⟨c4217M,
  GhostNGram.check_neverHalts c4217M c4217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4217t_closed)⟩
noncomputable def c4218M : Machine 4 := unpackMachine4 9091188477
noncomputable def c4218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330c3c333c83fdc0c83f2c0f433103c4ff000c0cf030300fd
noncomputable def c4218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4218t⟩
theorem c4218t_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218t.values = true := by
  decide +kernel
noncomputable def c4218 : VerifiedNonhalting4 := ⟨c4218M,
  GhostNGram.check_neverHalts c4218M c4218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4218t_closed)⟩
noncomputable def c4219M : Machine 4 := unpackMachine4 10371188477
noncomputable def c4219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fdc0cb0fdccf40fd0ff403dc0f4f0c00c0c0c03c433d
noncomputable def c4219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c3cf030ccc30f0c3f2cfcb0f2ccc80f233c8ff2
noncomputable def c4219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4219tl c4219tr
noncomputable def c4219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4219t⟩
theorem c4219tl_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219tl.values = true := by
  decide +kernel
theorem c4219tr_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219tr.values = true := by
  decide +kernel
theorem c4219t_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4219tl c4219tr (by decide +kernel) c4219tl_closed c4219tr_closed
noncomputable def c4219 : VerifiedNonhalting4 := ⟨c4219M,
  GhostNGram.check_neverHalts c4219M c4219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4219t_closed)⟩
noncomputable def c4220M : Machine 4 := unpackMachine4 18051188477
noncomputable def c4220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0320ff73fd33c80fdc3c703dc0c403030c0c0c03c70fd
noncomputable def c4220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffc3f33fc3ff3f0c3c3cf0ccc3ffcbc03f30ffc3
noncomputable def c4220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4220tl c4220tr
noncomputable def c4220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4220t⟩
theorem c4220tl_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220tl.values = true := by
  decide +kernel
theorem c4220tr_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220tr.values = true := by
  decide +kernel
theorem c4220t_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4220tl c4220tr (by decide +kernel) c4220tl_closed c4220tr_closed
noncomputable def c4220 : VerifiedNonhalting4 := ⟨c4220M,
  GhostNGram.check_neverHalts c4220M c4220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4220t_closed)⟩
noncomputable def c4221M : Machine 4 := unpackMachine4 23171188477
noncomputable def c4221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3ff33c83f2330c0fd0ff40f100c0c0cc0f7032
noncomputable def c4221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4221t⟩
theorem c4221t_closed : every (GhostNGram.checkLocal c4221M c4221S 1) c4221t.values = true := by
  decide +kernel
noncomputable def c4221 : VerifiedNonhalting4 := ⟨c4221M,
  GhostNGram.check_neverHalts c4221M c4221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4221t_closed)⟩
noncomputable def c4222M : Machine 4 := unpackMachine4 201508477
noncomputable def c4222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800cdc0334c032c00c400f1000c030300c03300f1
noncomputable def c4222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c0cc3c330cccc3c0c38c30e30cc8c00e00c3830c3
noncomputable def c4222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c4222tl c4222tr
noncomputable def c4222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c4222t⟩
theorem c4222tl_closed : every (GhostNGram.checkLocal c4222M c4222S 2) c4222tl.values = true := by
  decide +kernel
theorem c4222tr_closed : every (GhostNGram.checkLocal c4222M c4222S 2) c4222tr.values = true := by
  decide +kernel
theorem c4222t_closed : every (GhostNGram.checkLocal c4222M c4222S 2) c4222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c4222tl c4222tr (by decide +kernel) c4222tl_closed c4222tr_closed
noncomputable def c4222 : VerifiedNonhalting4 := ⟨c4222M,
  GhostNGram.check_neverHalts c4222M c4222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4222t_closed)⟩
noncomputable def c4223M : Machine 4 := unpackMachine4 201516477
noncomputable def c4223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c800ec0cb0cd00c80f200340f1c3c4c0c00c0c3000c40cd
noncomputable def c4223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0c303cc0c003033b0cec00cf03
noncomputable def c4223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4223tl c4223tr
noncomputable def c4223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4223t⟩
theorem c4223tl_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223tl.values = true := by
  decide +kernel
theorem c4223tr_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223tr.values = true := by
  decide +kernel
theorem c4223t_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4223tl c4223tr (by decide +kernel) c4223tl_closed c4223tr_closed
noncomputable def c4223 : VerifiedNonhalting4 := ⟨c4223M,
  GhostNGram.check_neverHalts c4223M c4223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4223t_closed)⟩
noncomputable def c4224M : Machine 4 := unpackMachine4 201588477
noncomputable def c4224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800fdc03f4c032c00c400f1000c030300c03300f1
noncomputable def c4224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c0fc3c3f0ccfc3c0f38c3ce30fc8c00e00f3830c3
noncomputable def c4224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c4224tl c4224tr
noncomputable def c4224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c4224t⟩
theorem c4224tl_closed : every (GhostNGram.checkLocal c4224M c4224S 2) c4224tl.values = true := by
  decide +kernel
theorem c4224tr_closed : every (GhostNGram.checkLocal c4224M c4224S 2) c4224tr.values = true := by
  decide +kernel
theorem c4224t_closed : every (GhostNGram.checkLocal c4224M c4224S 2) c4224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c4224tl c4224tr (by decide +kernel) c4224tl_closed c4224tr_closed
noncomputable def c4224 : VerifiedNonhalting4 := ⟨c4224M,
  GhostNGram.check_neverHalts c4224M c4224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4224t_closed)⟩
noncomputable def c4225M : Machine 4 := unpackMachine4 201596477
noncomputable def c4225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803d03f70fd00c40f100c0c3030330f1
noncomputable def c4225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c3c0380cec33b0c3
noncomputable def c4225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4225tl c4225tr
noncomputable def c4225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4225t⟩
theorem c4225tl_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225tl.values = true := by
  decide +kernel
theorem c4225tr_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225tr.values = true := by
  decide +kernel
theorem c4225t_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4225tl c4225tr (by decide +kernel) c4225tl_closed c4225tr_closed
noncomputable def c4225 : VerifiedNonhalting4 := ⟨c4225M,
  GhostNGram.check_neverHalts c4225M c4225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4225t_closed)⟩
noncomputable def c4226M : Machine 4 := unpackMachine4 214308477
noncomputable def c4226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c40cdc0c8c0c00c0c303cc0f0c
noncomputable def c4226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c3380c3330c30ec3c800ec03b30e
noncomputable def c4226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4226tl c4226tr
noncomputable def c4226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4226t⟩
theorem c4226tl_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226tl.values = true := by
  decide +kernel
theorem c4226tr_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226tr.values = true := by
  decide +kernel
theorem c4226t_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4226tl c4226tr (by decide +kernel) c4226tl_closed c4226tr_closed
noncomputable def c4226 : VerifiedNonhalting4 := ⟨c4226M,
  GhostNGram.check_neverHalts c4226M c4226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4226t_closed)⟩
noncomputable def c4227M : Machine 4 := unpackMachine4 214316477
noncomputable def c4227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80f103370323cc0c0c00c0c300cc0f0c
noncomputable def c4227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30c0ccc30f0c0cec3cb00ecc3b0ce
noncomputable def c4227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4227tl c4227tr
noncomputable def c4227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4227t⟩
theorem c4227tl_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227tl.values = true := by
  decide +kernel
theorem c4227tr_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227tr.values = true := by
  decide +kernel
theorem c4227t_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4227tl c4227tr (by decide +kernel) c4227tl_closed c4227tr_closed
noncomputable def c4227 : VerifiedNonhalting4 := ⟨c4227M,
  GhostNGram.check_neverHalts c4227M c4227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4227t_closed)⟩
noncomputable def c4228M : Machine 4 := unpackMachine4 214388477
noncomputable def c4228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c80f103f70323cc0c0c00c0c300cc0f0c
noncomputable def c4228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f3ce330c3c3033b0cecfcb00ecc383ce
noncomputable def c4228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4228tl c4228tr
noncomputable def c4228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4228t⟩
theorem c4228tl_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228tl.values = true := by
  decide +kernel
theorem c4228tr_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228tr.values = true := by
  decide +kernel
theorem c4228t_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4228tl c4228tr (by decide +kernel) c4228tl_closed c4228tr_closed
noncomputable def c4228 : VerifiedNonhalting4 := ⟨c4228M,
  GhostNGram.check_neverHalts c4228M c4228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4228t_closed)⟩
noncomputable def c4229M : Machine 4 := unpackMachine4 214396477
noncomputable def c4229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c300f103f4f3000c0c300cc0c0c
noncomputable def c4229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c0cec3cb00ecc3b0ce
noncomputable def c4229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4229tl c4229tr
noncomputable def c4229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4229t⟩
theorem c4229tl_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229tl.values = true := by
  decide +kernel
theorem c4229tr_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229tr.values = true := by
  decide +kernel
theorem c4229t_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4229tl c4229tr (by decide +kernel) c4229tl_closed c4229tr_closed
noncomputable def c4229 : VerifiedNonhalting4 := ⟨c4229M,
  GhostNGram.check_neverHalts c4229M c4229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4229t_closed)⟩
noncomputable def c4230M : Machine 4 := unpackMachine4 217508477
noncomputable def c4230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03c40cd30c4f0c00c4f31ffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c4230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3cf3b30ec3380c3c03b3f2003b332c0c8332c3c830e
noncomputable def c4230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4230tl c4230tr
noncomputable def c4230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4230t⟩
theorem c4230tl_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tl.values = true := by
  decide +kernel
theorem c4230tr_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tr.values = true := by
  decide +kernel
theorem c4230t_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4230tl c4230tr (by decide +kernel) c4230tl_closed c4230tr_closed
noncomputable def c4230 : VerifiedNonhalting4 := ⟨c4230M,
  GhostNGram.check_neverHalts c4230M c4230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4230t_closed)⟩
noncomputable def c4231M : Machine 4 := unpackMachine4 217588477
noncomputable def c4231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c310cc4ff000c3c3033c0c0c
noncomputable def c4231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3ce330f00e0ff70320fc80ce
noncomputable def c4231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4231tl c4231tr
noncomputable def c4231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4231t⟩
theorem c4231tl_closed : every (GhostNGram.checkLocal c4231M c4231S 1) c4231tl.values = true := by
  decide +kernel
theorem c4231tr_closed : every (GhostNGram.checkLocal c4231M c4231S 1) c4231tr.values = true := by
  decide +kernel
theorem c4231t_closed : every (GhostNGram.checkLocal c4231M c4231S 1) c4231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4231tl c4231tr (by decide +kernel) c4231tl_closed c4231tr_closed
noncomputable def c4231 : VerifiedNonhalting4 := ⟨c4231M,
  GhostNGram.check_neverHalts c4231M c4231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4231t_closed)⟩
noncomputable def c4232M : Machine 4 := unpackMachine4 7900644477
noncomputable def c4232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0f30ec3cb00ec33b332c0c8c323c300300cc0c0c03c4f32
noncomputable def c4232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4232t⟩
theorem c4232t_closed : every (GhostNGram.checkLocal c4232M c4232S 1) c4232t.values = true := by
  decide +kernel
noncomputable def c4232 : VerifiedNonhalting4 := ⟨c4232M,
  GhostNGram.check_neverHalts c4232M c4232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4232t_closed)⟩
noncomputable def c4233M : Machine 4 := unpackMachine4 20700644477
noncomputable def c4233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f10fc70323c30ccc00c03f03030fcc
noncomputable def c4233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ce330cfc3c03b30e3ccb0f2cfcb0ce
noncomputable def c4233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4233tl c4233tr
noncomputable def c4233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4233t⟩
theorem c4233tl_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233tl.values = true := by
  decide +kernel
theorem c4233tr_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233tr.values = true := by
  decide +kernel
theorem c4233t_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4233tl c4233tr (by decide +kernel) c4233tl_closed c4233tr_closed
noncomputable def c4233 : VerifiedNonhalting4 := ⟨c4233M,
  GhostNGram.check_neverHalts c4233M c4233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4233t_closed)⟩
noncomputable def c4234M : Machine 4 := unpackMachine4 21980644477
noncomputable def c4234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32c038cc303c43f100c0c0c3333032
noncomputable def c4234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4234t⟩
theorem c4234t_closed : every (GhostNGram.checkLocal c4234M c4234S 1) c4234t.values = true := by
  decide +kernel
noncomputable def c4234 : VerifiedNonhalting4 := ⟨c4234M,
  GhostNGram.check_neverHalts c4234M c4234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4234t_closed)⟩
noncomputable def c4235M : Machine 4 := unpackMachine4 230316477
noncomputable def c4235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0cdc0c80f203c70f100c0c3030300cd
noncomputable def c4235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0f30303fb0fe0c0cf03
noncomputable def c4235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4235tl c4235tr
noncomputable def c4235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4235t⟩
theorem c4235tl_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235tl.values = true := by
  decide +kernel
theorem c4235tr_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235tr.values = true := by
  decide +kernel
theorem c4235t_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4235tl c4235tr (by decide +kernel) c4235tl_closed c4235tr_closed
noncomputable def c4235 : VerifiedNonhalting4 := ⟨c4235M,
  GhostNGram.check_neverHalts c4235M c4235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4235t_closed)⟩
noncomputable def c4236M : Machine 4 := unpackMachine4 230396477
noncomputable def c4236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3fb03e03f8cc3c3f70f103f4c0c00c0c3003c7032
noncomputable def c4236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4236t⟩
theorem c4236t_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236t.values = true := by
  decide +kernel
noncomputable def c4236 : VerifiedNonhalting4 := ⟨c4236M,
  GhostNGram.check_neverHalts c4236M c4236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4236t_closed)⟩
noncomputable def c4237M : Machine 4 := unpackMachine4 233508477
noncomputable def c4237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c3c303030c31
noncomputable def c4237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbf3e330c33ef337032c0fb33e
noncomputable def c4237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4237tl c4237tr
noncomputable def c4237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4237t⟩
theorem c4237tl_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237tl.values = true := by
  decide +kernel
theorem c4237tr_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237tr.values = true := by
  decide +kernel
theorem c4237t_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4237tl c4237tr (by decide +kernel) c4237tl_closed c4237tr_closed
noncomputable def c4237 : VerifiedNonhalting4 := ⟨c4237M,
  GhostNGram.check_neverHalts c4237M c4237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4237t_closed)⟩
noncomputable def c4238M : Machine 4 := unpackMachine4 233588477
noncomputable def c4238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8cc3c0cb03e0ff80f1c3c4c0c00c3c3030c4cfd
noncomputable def c4238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4238t⟩
theorem c4238t_closed : every (GhostNGram.checkLocal c4238M c4238S 1) c4238t.values = true := by
  decide +kernel
noncomputable def c4238 : VerifiedNonhalting4 := ⟨c4238M,
  GhostNGram.check_neverHalts c4238M c4238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4238t_closed)⟩
noncomputable def c4239M : Machine 4 := unpackMachine4 21996644477
noncomputable def c4239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7ccc00c0c0c33300f1
noncomputable def c4239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffcc303ff03effc703230c8cc3
noncomputable def c4239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4239tl c4239tr
noncomputable def c4239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4239t⟩
theorem c4239tl_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239tl.values = true := by
  decide +kernel
theorem c4239tr_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239tr.values = true := by
  decide +kernel
theorem c4239t_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4239tl c4239tr (by decide +kernel) c4239tl_closed c4239tr_closed
noncomputable def c4239 : VerifiedNonhalting4 := ⟨c4239M,
  GhostNGram.check_neverHalts c4239M c4239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4239t_closed)⟩
noncomputable def c4240M : Machine 4 := unpackMachine4 246308477
noncomputable def c4240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c4240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c3fb3fe030f03e0cfb3f2cccb0f200fb33e
noncomputable def c4240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4240tl c4240tr
noncomputable def c4240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4240t⟩
theorem c4240tl_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240tl.values = true := by
  decide +kernel
theorem c4240tr_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240tr.values = true := by
  decide +kernel
theorem c4240t_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4240tl c4240tr (by decide +kernel) c4240tl_closed c4240tr_closed
noncomputable def c4240 : VerifiedNonhalting4 := ⟨c4240M,
  GhostNGram.check_neverHalts c4240M c4240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4240t_closed)⟩
noncomputable def c4241M : Machine 4 := unpackMachine4 246316477
noncomputable def c4241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34fcc03c43f13fc0c0c00c0cf00fc0ccc
noncomputable def c4241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3fe0c0ccc303fb0fe03c83f2c0f83fe
noncomputable def c4241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4241tl c4241tr
noncomputable def c4241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4241t⟩
theorem c4241tl_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241tl.values = true := by
  decide +kernel
theorem c4241tr_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241tr.values = true := by
  decide +kernel
theorem c4241t_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4241tl c4241tr (by decide +kernel) c4241tl_closed c4241tr_closed
noncomputable def c4241 : VerifiedNonhalting4 := ⟨c4241M,
  GhostNGram.check_neverHalts c4241M c4241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4241t_closed)⟩
noncomputable def c4242M : Machine 4 := unpackMachine4 246388477
noncomputable def c4242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ffb3fe330c0fec0c83f2c0fb0fe
noncomputable def c4242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4242tl c4242tr
noncomputable def c4242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4242t⟩
theorem c4242tl_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242tl.values = true := by
  decide +kernel
theorem c4242tr_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242tr.values = true := by
  decide +kernel
theorem c4242t_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4242tl c4242tr (by decide +kernel) c4242tl_closed c4242tr_closed
noncomputable def c4242 : VerifiedNonhalting4 := ⟨c4242M,
  GhostNGram.check_neverHalts c4242M c4242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4242t_closed)⟩
noncomputable def c4243M : Machine 4 := unpackMachine4 246396477
noncomputable def c4243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fe330f0fec0cb03e03f83fe
noncomputable def c4243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4243tl c4243tr
noncomputable def c4243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4243t⟩
theorem c4243tl_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243tl.values = true := by
  decide +kernel
theorem c4243tr_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243tr.values = true := by
  decide +kernel
theorem c4243t_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4243tl c4243tr (by decide +kernel) c4243tl_closed c4243tr_closed
noncomputable def c4243 : VerifiedNonhalting4 := ⟨c4243M,
  GhostNGram.check_neverHalts c4243M c4243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4243t_closed)⟩
noncomputable def c4244M : Machine 4 := unpackMachine4 7932644477
noncomputable def c4244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0cb332c3c8f0c00c033030300f1
noncomputable def c4244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0f0fe3fcb03eccfb3fe
noncomputable def c4244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4244tl c4244tr
noncomputable def c4244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4244t⟩
theorem c4244tl_closed : every (GhostNGram.checkLocal c4244M c4244S 1) c4244tl.values = true := by
  decide +kernel
theorem c4244tr_closed : every (GhostNGram.checkLocal c4244M c4244S 1) c4244tr.values = true := by
  decide +kernel
theorem c4244t_closed : every (GhostNGram.checkLocal c4244M c4244S 1) c4244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4244tl c4244tr (by decide +kernel) c4244tl_closed c4244tr_closed
noncomputable def c4244 : VerifiedNonhalting4 := ⟨c4244M,
  GhostNGram.check_neverHalts c4244M c4244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4244t_closed)⟩
noncomputable def c4245M : Machine 4 := unpackMachine4 20732644477
noncomputable def c4245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcff8cc3c0f8cf23fcb0fe0fc4fcc03c4c0c00c03f03333032
noncomputable def c4245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4245t⟩
theorem c4245t_closed : every (GhostNGram.checkLocal c4245M c4245S 1) c4245t.values = true := by
  decide +kernel
noncomputable def c4245 : VerifiedNonhalting4 := ⟨c4245M,
  GhostNGram.check_neverHalts c4245M c4245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4245t_closed)⟩
noncomputable def c4246M : Machine 4 := unpackMachine4 22012644477
noncomputable def c4246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330c3ffc3f8ff2c0fb3fec0c80f10fc4ccc00c0c0c3f30cf2
noncomputable def c4246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4246t⟩
theorem c4246t_closed : every (GhostNGram.checkLocal c4246M c4246S 1) c4246t.values = true := by
  decide +kernel
noncomputable def c4246 : VerifiedNonhalting4 := ⟨c4246M,
  GhostNGram.check_neverHalts c4246M c4246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4246t_closed)⟩
noncomputable def c4247M : Machine 4 := unpackMachine4 2819092477
noncomputable def c4247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc030330cf0cc0300c3c0300330c0cc3c030000c0c0300c0c0c330
noncomputable def c4247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1c33c730f13c3c7f0f1003c700f13cc33f30cc00c430f1
noncomputable def c4247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c4247tll c4247tlr
noncomputable def c4247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cbc0f2c0334c032f00cbfcf1c00373cf1f33c43cf13f3c400cd
noncomputable def c4247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033ff3c33003fc00f0cf0f33c3cc30cf0c3fc30cf3c3
noncomputable def c4247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c4247trl c4247trr
noncomputable def c4247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c4247tl c4247tr
noncomputable def c4247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4247t⟩
theorem c4247tll_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247tll.values = true := by
  decide +kernel
theorem c4247tlr_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247tlr.values = true := by
  decide +kernel
theorem c4247tl_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c4247tll c4247tlr (by decide +kernel) c4247tll_closed c4247tlr_closed
theorem c4247trl_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247trl.values = true := by
  decide +kernel
theorem c4247trr_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247trr.values = true := by
  decide +kernel
theorem c4247tr_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c4247trl c4247trr (by decide +kernel) c4247trl_closed c4247trr_closed
theorem c4247t_closed : every (GhostNGram.checkLocal c4247M c4247S 2) c4247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c4247tl c4247tr (by decide +kernel) c4247tl_closed c4247tr_closed
noncomputable def c4247 : VerifiedNonhalting4 := ⟨c4247M,
  GhostNGram.check_neverHalts c4247M c4247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4247t_closed)⟩
noncomputable def c4248M : Machine 4 := unpackMachine4 2819108477
noncomputable def c4248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800cdc0334c032c00c400f1000c030300c03300f1
noncomputable def c4248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f00c3f030fc330cccc330cc830c30330c3cc3
noncomputable def c4248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c4248tl c4248tr
noncomputable def c4248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c4248t⟩
theorem c4248tl_closed : every (GhostNGram.checkLocal c4248M c4248S 2) c4248tl.values = true := by
  decide +kernel
theorem c4248tr_closed : every (GhostNGram.checkLocal c4248M c4248S 2) c4248tr.values = true := by
  decide +kernel
theorem c4248t_closed : every (GhostNGram.checkLocal c4248M c4248S 2) c4248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c4248tl c4248tr (by decide +kernel) c4248tl_closed c4248tr_closed
noncomputable def c4248 : VerifiedNonhalting4 := ⟨c4248M,
  GhostNGram.check_neverHalts c4248M c4248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4248t_closed)⟩
noncomputable def c4249M : Machine 4 := unpackMachine4 2819116477
noncomputable def c4249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033403100c0c3030300f1
noncomputable def c4249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc3003c0c30c0f3033c0f0c3
noncomputable def c4249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4249tl c4249tr
noncomputable def c4249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4249t⟩
theorem c4249tl_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249tl.values = true := by
  decide +kernel
theorem c4249tr_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249tr.values = true := by
  decide +kernel
theorem c4249t_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4249tl c4249tr (by decide +kernel) c4249tl_closed c4249tr_closed
noncomputable def c4249 : VerifiedNonhalting4 := ⟨c4249M,
  GhostNGram.check_neverHalts c4249M c4249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4249t_closed)⟩
noncomputable def c4250M : Machine 4 := unpackMachine4 2819188477
noncomputable def c4250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f203f70fd0ff40f1c3c4c0c00c0c3000c403d
noncomputable def c4250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33c3c3cf0cff20fcb3f2330cfc3
noncomputable def c4250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4250tl c4250tr
noncomputable def c4250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4250t⟩
theorem c4250tl_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250tl.values = true := by
  decide +kernel
theorem c4250tr_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250tr.values = true := by
  decide +kernel
theorem c4250t_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4250tl c4250tr (by decide +kernel) c4250tl_closed c4250tr_closed
noncomputable def c4250 : VerifiedNonhalting4 := ⟨c4250M,
  GhostNGram.check_neverHalts c4250M c4250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4250t_closed)⟩
noncomputable def c4251M : Machine 4 := unpackMachine4 2819196477
noncomputable def c4251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803d03f70fd00c40f100c0c3030330f1
noncomputable def c4251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003f00f033f3c3c30ccc30f0cfc3
noncomputable def c4251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c4251tl c4251tr
noncomputable def c4251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4251t⟩
theorem c4251tl_closed : every (GhostNGram.checkLocal c4251M c4251S 1) c4251tl.values = true := by
  decide +kernel
theorem c4251tr_closed : every (GhostNGram.checkLocal c4251M c4251S 1) c4251tr.values = true := by
  decide +kernel
theorem c4251t_closed : every (GhostNGram.checkLocal c4251M c4251S 1) c4251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c4251tl c4251tr (by decide +kernel) c4251tl_closed c4251tr_closed
noncomputable def c4251 : VerifiedNonhalting4 := ⟨c4251M,
  GhostNGram.check_neverHalts c4251M c4251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4251t_closed)⟩
noncomputable def c4252M : Machine 4 := unpackMachine4 7939092477
noncomputable def c4252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00fcc3ccc3cccb0f23f0c0cd3c300f13cc003030c03303033032
noncomputable def c4252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4252t⟩
theorem c4252t_closed : every (GhostNGram.checkLocal c4252M c4252S 1) c4252t.values = true := by
  decide +kernel
noncomputable def c4252 : VerifiedNonhalting4 := ⟨c4252M,
  GhostNGram.check_neverHalts c4252M c4252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4252t_closed)⟩
noncomputable def c4253M : Machine 4 := unpackMachine4 7939108477
noncomputable def c4253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c40cdc0c8c0c00c0c303cc0f0c
noncomputable def c4253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03c30fcc3cfc3c3c80c3330c00f
noncomputable def c4253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4253tl c4253tr
noncomputable def c4253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4253t⟩
theorem c4253tl_closed : every (GhostNGram.checkLocal c4253M c4253S 1) c4253tl.values = true := by
  decide +kernel
theorem c4253tr_closed : every (GhostNGram.checkLocal c4253M c4253S 1) c4253tr.values = true := by
  decide +kernel
theorem c4253t_closed : every (GhostNGram.checkLocal c4253M c4253S 1) c4253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4253tl c4253tr (by decide +kernel) c4253tl_closed c4253tr_closed
noncomputable def c4253 : VerifiedNonhalting4 := ⟨c4253M,
  GhostNGram.check_neverHalts c4253M c4253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4253t_closed)⟩
noncomputable def c4254M : Machine 4 := unpackMachine4 7939116477
noncomputable def c4254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c303030ccc303c40cd00c0c303033032
noncomputable def c4254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4254t⟩
theorem c4254t_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254t.values = true := by
  decide +kernel
noncomputable def c4254 : VerifiedNonhalting4 := ⟨c4254M,
  GhostNGram.check_neverHalts c4254M c4254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4254t_closed)⟩
noncomputable def c4255M : Machine 4 := unpackMachine4 7939188477
noncomputable def c4255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c80f103f70323cc0c0c00c0c300cc0f0c
noncomputable def c4255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3f0f00fcfc8cc30f0f30f
noncomputable def c4255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4255tl c4255tr
noncomputable def c4255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4255t⟩
theorem c4255tl_closed : every (GhostNGram.checkLocal c4255M c4255S 1) c4255tl.values = true := by
  decide +kernel
theorem c4255tr_closed : every (GhostNGram.checkLocal c4255M c4255S 1) c4255tr.values = true := by
  decide +kernel
theorem c4255t_closed : every (GhostNGram.checkLocal c4255M c4255S 1) c4255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4255tl c4255tr (by decide +kernel) c4255tl_closed c4255tr_closed
noncomputable def c4255 : VerifiedNonhalting4 := ⟨c4255M,
  GhostNGram.check_neverHalts c4255M c4255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4255t_closed)⟩
noncomputable def c4256M : Machine 4 := unpackMachine4 7939196477
noncomputable def c4256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c300f103f4f3000c0c300cc0c0c
noncomputable def c4256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033cfc3c3c8cc30f0f00f
noncomputable def c4256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4256tl c4256tr
noncomputable def c4256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4256t⟩
theorem c4256tl_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256tl.values = true := by
  decide +kernel
theorem c4256tr_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256tr.values = true := by
  decide +kernel
theorem c4256t_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4256tl c4256tr (by decide +kernel) c4256tl_closed c4256tr_closed
noncomputable def c4256 : VerifiedNonhalting4 := ⟨c4256M,
  GhostNGram.check_neverHalts c4256M c4256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4256t_closed)⟩
noncomputable def c4257M : Machine 4 := unpackMachine4 9219092477
noncomputable def c4257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334f3103c4c310c30f0c0cc7ff0f3c0ff0fcc0030f0c033033c0c0c
noncomputable def c4257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f30f3f0f00f033ccc30fcb3f203c8fcdc0cb332c3c83c3
noncomputable def c4257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4257tl c4257tr
noncomputable def c4257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4257t⟩
theorem c4257tl_closed : every (GhostNGram.checkLocal c4257M c4257S 1) c4257tl.values = true := by
  decide +kernel
theorem c4257tr_closed : every (GhostNGram.checkLocal c4257M c4257S 1) c4257tr.values = true := by
  decide +kernel
theorem c4257t_closed : every (GhostNGram.checkLocal c4257M c4257S 1) c4257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4257tl c4257tr (by decide +kernel) c4257tl_closed c4257tr_closed
noncomputable def c4257 : VerifiedNonhalting4 := ⟨c4257M,
  GhostNGram.check_neverHalts c4257M c4257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4257t_closed)⟩
noncomputable def c4258M : Machine 4 := unpackMachine4 10499044477
noncomputable def c4258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb33203c403200c0c0c3c33032
noncomputable def c4258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0c3f30f033c00f030ccc33f0f00f
noncomputable def c4258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4258tl c4258tr
noncomputable def c4258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4258t⟩
theorem c4258tl_closed : every (GhostNGram.checkLocal c4258M c4258S 1) c4258tl.values = true := by
  decide +kernel
theorem c4258tr_closed : every (GhostNGram.checkLocal c4258M c4258S 1) c4258tr.values = true := by
  decide +kernel
theorem c4258t_closed : every (GhostNGram.checkLocal c4258M c4258S 1) c4258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4258tl c4258tr (by decide +kernel) c4258tl_closed c4258tr_closed
noncomputable def c4258 : VerifiedNonhalting4 := ⟨c4258M,
  GhostNGram.check_neverHalts c4258M c4258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4258t_closed)⟩
noncomputable def c4259M : Machine 4 := unpackMachine4 14339092477
noncomputable def c4259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0cd0cc33330c003c733300c0300330000c330300ccc3300c
noncomputable def c4259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ff333fc33c3ccf0cc03f333c830c333334c032303cb30c3
noncomputable def c4259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c4259tl c4259tr
noncomputable def c4259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c4259t⟩
theorem c4259tl_closed : every (GhostNGram.checkLocal c4259M c4259S 2) c4259tl.values = true := by
  decide +kernel
theorem c4259tr_closed : every (GhostNGram.checkLocal c4259M c4259S 2) c4259tr.values = true := by
  decide +kernel
theorem c4259t_closed : every (GhostNGram.checkLocal c4259M c4259S 2) c4259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c4259tl c4259tr (by decide +kernel) c4259tl_closed c4259tr_closed
noncomputable def c4259 : VerifiedNonhalting4 := ⟨c4259M,
  GhostNGram.check_neverHalts c4259M c4259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4259t_closed)⟩
noncomputable def c4260M : Machine 4 := unpackMachine4 14339108477
noncomputable def c4260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc800f130334c032cc030330c000c330300c033330c
noncomputable def c4260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccff300fcc0ff033fc33c3303c830c3cc30f33c3
noncomputable def c4260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c4260tl c4260tr
noncomputable def c4260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c4260t⟩
theorem c4260tl_closed : every (GhostNGram.checkLocal c4260M c4260S 2) c4260tl.values = true := by
  decide +kernel
theorem c4260tr_closed : every (GhostNGram.checkLocal c4260M c4260S 2) c4260tr.values = true := by
  decide +kernel
theorem c4260t_closed : every (GhostNGram.checkLocal c4260M c4260S 2) c4260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c4260tl c4260tr (by decide +kernel) c4260tl_closed c4260tr_closed
noncomputable def c4260 : VerifiedNonhalting4 := ⟨c4260M,
  GhostNGram.check_neverHalts c4260M c4260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4260t_closed)⟩
noncomputable def c4261M : Machine 4 := unpackMachine4 14339116477
noncomputable def c4261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c3cc0cf03c30f03203370cd03c403030c0c0cc3c4303
noncomputable def c4261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4261t⟩
theorem c4261t_closed : every (GhostNGram.checkLocal c4261M c4261S 1) c4261t.values = true := by
  decide +kernel
noncomputable def c4261 : VerifiedNonhalting4 := ⟨c4261M,
  GhostNGram.check_neverHalts c4261M c4261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4261t_closed)⟩
noncomputable def c4262M : Machine 4 := unpackMachine4 14339196477
noncomputable def c4262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffcf0ccc30f0cfc3c3f70f103f4c0c00c0c3003c7032
noncomputable def c4262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4262t⟩
theorem c4262t_closed : every (GhostNGram.checkLocal c4262M c4262S 1) c4262t.values = true := by
  decide +kernel
noncomputable def c4262 : VerifiedNonhalting4 := ⟨c4262M,
  GhostNGram.check_neverHalts c4262M c4262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4262t_closed)⟩
noncomputable def c4263M : Machine 4 := unpackMachine4 15619092477
noncomputable def c4263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1303730c30c40f1c030c0c00c3c30003030c
noncomputable def c4263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f03fc3c3cf0c03f030f0c300cb03203c8cc3
noncomputable def c4263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4263tl c4263tr
noncomputable def c4263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4263t⟩
theorem c4263tl_closed : every (GhostNGram.checkLocal c4263M c4263S 1) c4263tl.values = true := by
  decide +kernel
theorem c4263tr_closed : every (GhostNGram.checkLocal c4263M c4263S 1) c4263tr.values = true := by
  decide +kernel
theorem c4263t_closed : every (GhostNGram.checkLocal c4263M c4263S 1) c4263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4263tl c4263tr (by decide +kernel) c4263tl_closed c4263tr_closed
noncomputable def c4263 : VerifiedNonhalting4 := ⟨c4263M,
  GhostNGram.check_neverHalts c4263M c4263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4263t_closed)⟩
noncomputable def c4264M : Machine 4 := unpackMachine4 15619116477
noncomputable def c4264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c3c303030c31
noncomputable def c4264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffcc3f337032330f03f
noncomputable def c4264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4264tl c4264tr
noncomputable def c4264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4264t⟩
theorem c4264tl_closed : every (GhostNGram.checkLocal c4264M c4264S 1) c4264tl.values = true := by
  decide +kernel
theorem c4264tr_closed : every (GhostNGram.checkLocal c4264M c4264S 1) c4264tr.values = true := by
  decide +kernel
theorem c4264t_closed : every (GhostNGram.checkLocal c4264M c4264S 1) c4264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4264tl c4264tr (by decide +kernel) c4264tl_closed c4264tr_closed
noncomputable def c4264 : VerifiedNonhalting4 := ⟨c4264M,
  GhostNGram.check_neverHalts c4264M c4264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4264t_closed)⟩
noncomputable def c4265M : Machine 4 := unpackMachine4 15619196477
noncomputable def c4265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0c8cc3c0fc0f1c3c4c0c00c3c3030c4cfd
noncomputable def c4265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4265t⟩
theorem c4265t_closed : every (GhostNGram.checkLocal c4265M c4265S 1) c4265t.values = true := by
  decide +kernel
noncomputable def c4265 : VerifiedNonhalting4 := ⟨c4265M,
  GhostNGram.check_neverHalts c4265M c4265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4265t_closed)⟩
noncomputable def c4266M : Machine 4 := unpackMachine4 20739060477
noncomputable def c4266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330f03f03343cdc0c803103c4cf000c0c30303000d
noncomputable def c4266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4266t⟩
theorem c4266t_closed : every (GhostNGram.checkLocal c4266M c4266S 1) c4266t.values = true := by
  decide +kernel
noncomputable def c4266 : VerifiedNonhalting4 := ⟨c4266M,
  GhostNGram.check_neverHalts c4266M c4266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4266t_closed)⟩
noncomputable def c4267M : Machine 4 := unpackMachine4 20739092477
noncomputable def c4267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c300f10f34ff000c033033c0c0c
noncomputable def c4267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fcfc3c3cb3f2330f03f
noncomputable def c4267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4267tl c4267tr
noncomputable def c4267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4267t⟩
theorem c4267tl_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267tl.values = true := by
  decide +kernel
theorem c4267tr_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267tr.values = true := by
  decide +kernel
theorem c4267t_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4267tl c4267tr (by decide +kernel) c4267tl_closed c4267tr_closed
noncomputable def c4267 : VerifiedNonhalting4 := ⟨c4267M,
  GhostNGram.check_neverHalts c4267M c4267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4267t_closed)⟩
noncomputable def c4268M : Machine 4 := unpackMachine4 20739100477
noncomputable def c4268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc3cdc0c8cc3303033100c0cf03fc00f1
noncomputable def c4268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4268t⟩
theorem c4268t_closed : every (GhostNGram.checkLocal c4268M c4268S 1) c4268t.values = true := by
  decide +kernel
noncomputable def c4268 : VerifiedNonhalting4 := ⟨c4268M,
  GhostNGram.check_neverHalts c4268M c4268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4268t_closed)⟩
noncomputable def c4269M : Machine 4 := unpackMachine4 20739140477
noncomputable def c4269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c7cf000c3c3033c0c0c
noncomputable def c4269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30fffdf3f43fd3ff7032
noncomputable def c4269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4269tl c4269tr
noncomputable def c4269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4269t⟩
theorem c4269tl_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269tl.values = true := by
  decide +kernel
theorem c4269tr_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269tr.values = true := by
  decide +kernel
theorem c4269t_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4269tl c4269tr (by decide +kernel) c4269tl_closed c4269tr_closed
noncomputable def c4269 : VerifiedNonhalting4 := ⟨c4269M,
  GhostNGram.check_neverHalts c4269M c4269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4269t_closed)⟩
noncomputable def c4270M : Machine 4 := unpackMachine4 23299044477
noncomputable def c4270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccc30f0f03fc0c8cf200c0c0c03c43f2
noncomputable def c4270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4270t⟩
theorem c4270t_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270t.values = true := by
  decide +kernel
noncomputable def c4270 : VerifiedNonhalting4 := ⟨c4270M,
  GhostNGram.check_neverHalts c4270M c4270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4270t_closed)⟩
noncomputable def c4271M : Machine 4 := unpackMachine4 387044477
noncomputable def c4271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c30fc80f2c3cb3f2c0c8f0c03c4c0c00c03300c33332
noncomputable def c4271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4271t⟩
theorem c4271t_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271t.values = true := by
  decide +kernel
noncomputable def c4271 : VerifiedNonhalting4 := ⟨c4271M,
  GhostNGram.check_neverHalts c4271M c4271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4271t_closed)⟩
noncomputable def c4272M : Machine 4 := unpackMachine4 463852477
noncomputable def c4272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000c3030cf000c0c3003c3cf0
noncomputable def c4272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4f3103c43313330031c0c7331
noncomputable def c4272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c4272tll c4272tlr
noncomputable def c4272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f00ec0c800e000cfcd0f373cd03373f10c3730dc334032
noncomputable def c4272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4272tl c4272tr
noncomputable def c4272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4272t⟩
theorem c4272tll_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272tll.values = true := by
  decide +kernel
theorem c4272tlr_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272tlr.values = true := by
  decide +kernel
theorem c4272tl_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c4272tll c4272tlr (by decide +kernel) c4272tll_closed c4272tlr_closed
theorem c4272tr_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272tr.values = true := by
  decide +kernel
theorem c4272t_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4272tl c4272tr (by decide +kernel) c4272tl_closed c4272tr_closed
noncomputable def c4272 : VerifiedNonhalting4 := ⟨c4272M,
  GhostNGram.check_neverHalts c4272M c4272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4272t_closed)⟩
noncomputable def c4273M : Machine 4 := unpackMachine4 495852477
noncomputable def c4273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330f03e300f30dc03430dc0cb3f1c3c43f1333003003c0c0c03c400d
noncomputable def c4273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4273t⟩
theorem c4273t_closed : every (GhostNGram.checkLocal c4273M c4273S 1) c4273t.values = true := by
  decide +kernel
noncomputable def c4273 : VerifiedNonhalting4 := ⟨c4273M,
  GhostNGram.check_neverHalts c4273M c4273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4273t_closed)⟩
noncomputable def c4274M : Machine 4 := unpackMachine4 451060477
noncomputable def c4274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c8cc303c4030303030d
noncomputable def c4274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4274t⟩
theorem c4274t_closed : every (GhostNGram.checkLocal c4274M c4274S 1) c4274t.values = true := by
  decide +kernel
noncomputable def c4274 : VerifiedNonhalting4 := ⟨c4274M,
  GhostNGram.check_neverHalts c4274M c4274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4274t_closed)⟩
noncomputable def c4275M : Machine 4 := unpackMachine4 476668477
noncomputable def c4275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320cc80f10c343cd3030f0c00c0cf03fc0331
noncomputable def c4275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3330c3c3cfc80ce03cb0f20fc83ce
noncomputable def c4275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4275tl c4275tr
noncomputable def c4275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4275t⟩
theorem c4275tl_closed : every (GhostNGram.checkLocal c4275M c4275S 1) c4275tl.values = true := by
  decide +kernel
theorem c4275tr_closed : every (GhostNGram.checkLocal c4275M c4275S 1) c4275tr.values = true := by
  decide +kernel
theorem c4275t_closed : every (GhostNGram.checkLocal c4275M c4275S 1) c4275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4275tl c4275tr (by decide +kernel) c4275tl_closed c4275tr_closed
noncomputable def c4275 : VerifiedNonhalting4 := ⟨c4275M,
  GhostNGram.check_neverHalts c4275M c4275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4275t_closed)⟩
noncomputable def c4276M : Machine 4 := unpackMachine4 508668477
noncomputable def c4276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30ff8cc30fcb03203c80fe0c3433103c4ff000c0cf030303cd
noncomputable def c4276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4276t⟩
theorem c4276t_closed : every (GhostNGram.checkLocal c4276M c4276S 1) c4276t.values = true := by
  decide +kernel
noncomputable def c4276 : VerifiedNonhalting4 := ⟨c4276M,
  GhostNGram.check_neverHalts c4276M c4276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4276t_closed)⟩
noncomputable def c4277M : Machine 4 := unpackMachine4 1731076477
noncomputable def c4277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3033f0320f34032030c33103c400c00c0cf0303030d
noncomputable def c4277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4277t⟩
theorem c4277t_closed : every (GhostNGram.checkLocal c4277M c4277S 1) c4277t.values = true := by
  decide +kernel
noncomputable def c4277 : VerifiedNonhalting4 := ⟨c4277M,
  GhostNGram.check_neverHalts c4277M c4277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4277t_closed)⟩
noncomputable def c4278M : Machine 4 := unpackMachine4 3011076477
noncomputable def c4278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3433103c4c0c00c0c3033c0031
noncomputable def c4278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc3003c00303343cdc0c80c3
noncomputable def c4278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c4278tl c4278tr
noncomputable def c4278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4278t⟩
theorem c4278tl_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278tl.values = true := by
  decide +kernel
theorem c4278tr_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278tr.values = true := by
  decide +kernel
theorem c4278t_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c4278tl c4278tr (by decide +kernel) c4278tl_closed c4278tr_closed
noncomputable def c4278 : VerifiedNonhalting4 := ⟨c4278M,
  GhostNGram.check_neverHalts c4278M c4278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4278t_closed)⟩
noncomputable def c4279M : Machine 4 := unpackMachine4 8131076477
noncomputable def c4279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433103c430d3fc0c0c00c033033c0f0c
noncomputable def c4279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0cfc3033c0c3cccb0f2cfc8cc3
noncomputable def c4279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4279tl c4279tr
noncomputable def c4279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4279t⟩
theorem c4279tl_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279tl.values = true := by
  decide +kernel
theorem c4279tr_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279tr.values = true := by
  decide +kernel
theorem c4279t_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4279tl c4279tr (by decide +kernel) c4279tl_closed c4279tr_closed
noncomputable def c4279 : VerifiedNonhalting4 := ⟨c4279M,
  GhostNGram.check_neverHalts c4279M c4279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4279t_closed)⟩
noncomputable def c4280M : Machine 4 := unpackMachine4 10691076477
noncomputable def c4280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80f10c343cd3030f0c00c0cf03fc0331
noncomputable def c4280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0cfc3033c0c3cccb0f2cfc8cc3
noncomputable def c4280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4280tl c4280tr
noncomputable def c4280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4280t⟩
theorem c4280tl_closed : every (GhostNGram.checkLocal c4280M c4280S 1) c4280tl.values = true := by
  decide +kernel
theorem c4280tr_closed : every (GhostNGram.checkLocal c4280M c4280S 1) c4280tr.values = true := by
  decide +kernel
theorem c4280t_closed : every (GhostNGram.checkLocal c4280M c4280S 1) c4280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4280tl c4280tr (by decide +kernel) c4280tl_closed c4280tr_closed
noncomputable def c4280 : VerifiedNonhalting4 := ⟨c4280M,
  GhostNGram.check_neverHalts c4280M c4280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4280t_closed)⟩
noncomputable def c4281M : Machine 4 := unpackMachine4 14531076477
noncomputable def c4281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc303fc3cdc0c80c30cc40f100c0cf0303030d
noncomputable def c4281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4281t⟩
theorem c4281t_closed : every (GhostNGram.checkLocal c4281M c4281S 1) c4281t.values = true := by
  decide +kernel
noncomputable def c4281 : VerifiedNonhalting4 := ⟨c4281M,
  GhostNGram.check_neverHalts c4281M c4281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4281t_closed)⟩
noncomputable def c4282M : Machine 4 := unpackMachine4 15811076477
noncomputable def c4282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303733103c70f13030c3100c3c3033c0331
noncomputable def c4282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0c3330f03fcf37032cc34ccd0f37003
noncomputable def c4282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c4282tl c4282tr
noncomputable def c4282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4282t⟩
theorem c4282tl_closed : every (GhostNGram.checkLocal c4282M c4282S 1) c4282tl.values = true := by
  decide +kernel
theorem c4282tr_closed : every (GhostNGram.checkLocal c4282M c4282S 1) c4282tr.values = true := by
  decide +kernel
theorem c4282t_closed : every (GhostNGram.checkLocal c4282M c4282S 1) c4282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c4282tl c4282tr (by decide +kernel) c4282tl_closed c4282tr_closed
noncomputable def c4282 : VerifiedNonhalting4 := ⟨c4282M,
  GhostNGram.check_neverHalts c4282M c4282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4282t_closed)⟩
noncomputable def c4283M : Machine 4 := unpackMachine4 23491076477
noncomputable def c4283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff030f0320fc8cc30c3433103c4ff000c0cf030303cd
noncomputable def c4283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4283t⟩
theorem c4283t_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283t.values = true := by
  decide +kernel
noncomputable def c4283 : VerifiedNonhalting4 := ⟨c4283M,
  GhostNGram.check_neverHalts c4283M c4283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4283t_closed)⟩
noncomputable def c4284M : Machine 4 := unpackMachine4 451092477
noncomputable def c4284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f332c3cb3f203c430d00c0c0c3c33032
noncomputable def c4284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4284t⟩
theorem c4284t_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284t.values = true := by
  decide +kernel
noncomputable def c4284 : VerifiedNonhalting4 := ⟨c4284M,
  GhostNGram.check_neverHalts c4284M c4284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4284t_closed)⟩
noncomputable def c4285M : Machine 4 := unpackMachine4 451108477
noncomputable def c4285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f10c34c0c00c0cf03fc0f0c
noncomputable def c4285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0f2c0c8332cccb3f2
noncomputable def c4285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4285tl c4285tr
noncomputable def c4285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4285t⟩
theorem c4285tl_closed : every (GhostNGram.checkLocal c4285M c4285S 1) c4285tl.values = true := by
  decide +kernel
theorem c4285tr_closed : every (GhostNGram.checkLocal c4285M c4285S 1) c4285tr.values = true := by
  decide +kernel
theorem c4285t_closed : every (GhostNGram.checkLocal c4285M c4285S 1) c4285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4285tl c4285tr (by decide +kernel) c4285tl_closed c4285tr_closed
noncomputable def c4285 : VerifiedNonhalting4 := ⟨c4285M,
  GhostNGram.check_neverHalts c4285M c4285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4285t_closed)⟩
noncomputable def c4286M : Machine 4 := unpackMachine4 451116477
noncomputable def c4286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c4c0c00c0c303cc0f0c
noncomputable def c4286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c303330f3f2c0cb332c3c8003
noncomputable def c4286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4286tl c4286tr
noncomputable def c4286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4286t⟩
theorem c4286tl_closed : every (GhostNGram.checkLocal c4286M c4286S 1) c4286tl.values = true := by
  decide +kernel
theorem c4286tr_closed : every (GhostNGram.checkLocal c4286M c4286S 1) c4286tr.values = true := by
  decide +kernel
theorem c4286t_closed : every (GhostNGram.checkLocal c4286M c4286S 1) c4286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4286tl c4286tr (by decide +kernel) c4286tl_closed c4286tr_closed
noncomputable def c4286 : VerifiedNonhalting4 := ⟨c4286M,
  GhostNGram.check_neverHalts c4286M c4286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4286t_closed)⟩
noncomputable def c4287M : Machine 4 := unpackMachine4 463932477
noncomputable def c4287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4c0c00c0c3033c0ccc
noncomputable def c4287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0cb00e000c3fdccf40fdc3f73fd
noncomputable def c4287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4287tl c4287tr
noncomputable def c4287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4287t⟩
theorem c4287tl_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287tl.values = true := by
  decide +kernel
theorem c4287tr_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287tr.values = true := by
  decide +kernel
theorem c4287t_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4287tl c4287tr (by decide +kernel) c4287tl_closed c4287tr_closed
noncomputable def c4287 : VerifiedNonhalting4 := ⟨c4287M,
  GhostNGram.check_neverHalts c4287M c4287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4287t_closed)⟩
noncomputable def c4288M : Machine 4 := unpackMachine4 495932477
noncomputable def c4288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c0c00c0c3033c0ccc
noncomputable def c4288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0cb03e300c3fdccf40fdc3f73fd
noncomputable def c4288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4288tl c4288tr
noncomputable def c4288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4288t⟩
theorem c4288tl_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288tl.values = true := by
  decide +kernel
theorem c4288tr_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288tr.values = true := by
  decide +kernel
theorem c4288t_closed : every (GhostNGram.checkLocal c4288M c4288S 1) c4288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4288tl c4288tr (by decide +kernel) c4288tl_closed c4288tr_closed
noncomputable def c4288 : VerifiedNonhalting4 := ⟨c4288M,
  GhostNGram.check_neverHalts c4288M c4288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4288t_closed)⟩
noncomputable def c4289M : Machine 4 := unpackMachine4 451140477
noncomputable def c4289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cf7f3dc0c8cf1f3c7c0c00c0c0c03c433d
noncomputable def c4289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4289t⟩
theorem c4289t_closed : every (GhostNGram.checkLocal c4289M c4289S 1) c4289t.values = true := by
  decide +kernel
noncomputable def c4289 : VerifiedNonhalting4 := ⟨c4289M,
  GhostNGram.check_neverHalts c4289M c4289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4289t_closed)⟩
noncomputable def c4290M : Machine 4 := unpackMachine4 8131148477
noncomputable def c4290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc3cfcb0f233c8ff2c0c80f10cf4c0c00c03303c33332
noncomputable def c4290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4290t⟩
theorem c4290t_closed : every (GhostNGram.checkLocal c4290M c4290S 1) c4290t.values = true := by
  decide +kernel
noncomputable def c4290 : VerifiedNonhalting4 := ⟨c4290M,
  GhostNGram.check_neverHalts c4290M c4290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4290t_closed)⟩
noncomputable def c4291M : Machine 4 := unpackMachine4 18371148477
noncomputable def c4291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8f3dfcf703230f7c3d00c0c0c03c433d
noncomputable def c4291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff30fc3ff3cbc03330ccff
noncomputable def c4291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4291tl c4291tr
noncomputable def c4291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4291t⟩
theorem c4291tl_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291tl.values = true := by
  decide +kernel
theorem c4291tr_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291tr.values = true := by
  decide +kernel
theorem c4291t_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4291tl c4291tr (by decide +kernel) c4291tl_closed c4291tr_closed
noncomputable def c4291 : VerifiedNonhalting4 := ⟨c4291M,
  GhostNGram.check_neverHalts c4291M c4291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4291t_closed)⟩
noncomputable def c4292M : Machine 4 := unpackMachine4 451156477
noncomputable def c4292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c8cc303c4030303033d
noncomputable def c4292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4292t⟩
theorem c4292t_closed : every (GhostNGram.checkLocal c4292M c4292S 1) c4292t.values = true := by
  decide +kernel
noncomputable def c4292 : VerifiedNonhalting4 := ⟨c4292M,
  GhostNGram.check_neverHalts c4292M c4292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4292t_closed)⟩
noncomputable def c4293M : Machine 4 := unpackMachine4 451180477
noncomputable def c4293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f332c3cb3f203c433d00c0c0c3c33032
noncomputable def c4293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4293t⟩
theorem c4293t_closed : every (GhostNGram.checkLocal c4293M c4293S 1) c4293t.values = true := by
  decide +kernel
noncomputable def c4293 : VerifiedNonhalting4 := ⟨c4293M,
  GhostNGram.check_neverHalts c4293M c4293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4293t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4294M : Machine 4 := unpackMachine4 451188477
noncomputable def c4294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc40f10cf4c0c00c0cf03fc0f0c
noncomputable def c4294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c3f2ccc80f2c3cb3f2
noncomputable def c4294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4294tl c4294tr
noncomputable def c4294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4294t⟩
theorem c4294tl_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tl.values = true := by
  decide +kernel
theorem c4294tr_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tr.values = true := by
  decide +kernel
theorem c4294t_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4294tl c4294tr (by decide +kernel) c4294tl_closed c4294tr_closed
noncomputable def c4294 : VerifiedNonhalting4 := ⟨c4294M,
  GhostNGram.check_neverHalts c4294M c4294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4294t_closed)⟩
noncomputable def c4295M : Machine 4 := unpackMachine4 451196477
noncomputable def c4295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4c0c00c0cf03fc0f0c
noncomputable def c4295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0f3f2c0cb332c3c80c3
noncomputable def c4295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4295tl c4295tr
noncomputable def c4295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4295t⟩
theorem c4295tl_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295tl.values = true := by
  decide +kernel
theorem c4295tr_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295tr.values = true := by
  decide +kernel
theorem c4295t_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4295tl c4295tr (by decide +kernel) c4295tl_closed c4295tr_closed
noncomputable def c4295 : VerifiedNonhalting4 := ⟨c4295M,
  GhostNGram.check_neverHalts c4295M c4295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4295t_closed)⟩
noncomputable def c4296M : Machine 4 := unpackMachine4 518244477
noncomputable def c4296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e330f00ecfc70320c380f1c3c4c0c00c00f033303f1
noncomputable def c4296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4296t⟩
theorem c4296t_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296t.values = true := by
  decide +kernel
noncomputable def c4296 : VerifiedNonhalting4 := ⟨c4296M,
  GhostNGram.check_neverHalts c4296M c4296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4296t_closed)⟩
noncomputable def c4297M : Machine 4 := unpackMachine4 521444477
noncomputable def c4297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc38cc303c40303033032
noncomputable def c4297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4297t⟩
theorem c4297t_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297t.values = true := by
  decide +kernel
noncomputable def c4297 : VerifiedNonhalting4 := ⟨c4297M,
  GhostNGram.check_neverHalts c4297M c4297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4297t_closed)⟩
noncomputable def c4298M : Machine 4 := unpackMachine4 524644477
noncomputable def c4298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0c30e0fcb3f2030c0f20ccb33203c40303030f0cc0cb0f2
noncomputable def c4298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4298t⟩
theorem c4298t_closed : every (GhostNGram.checkLocal c4298M c4298S 1) c4298t.values = true := by
  decide +kernel
noncomputable def c4298 : VerifiedNonhalting4 := ⟨c4298M,
  GhostNGram.check_neverHalts c4298M c4298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4298t_closed)⟩
noncomputable def c4299M : Machine 4 := unpackMachine4 527844477
noncomputable def c4299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3030f3f20c38cc3cccb0320cc8f0c00c0c0c03c70f2
noncomputable def c4299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4299t⟩
theorem c4299t_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299t.values = true := by
  decide +kernel
noncomputable def c4299 : VerifiedNonhalting4 := ⟨c4299M,
  GhostNGram.check_neverHalts c4299M c4299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4299t_closed)⟩
noncomputable def c4300M : Machine 4 := unpackMachine4 534244477
noncomputable def c4300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0f2cfc830e03c703200c0c0c3c33332
noncomputable def c4300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4300t⟩
theorem c4300t_closed : every (GhostNGram.checkLocal c4300M c4300S 1) c4300t.values = true := by
  decide +kernel
noncomputable def c4300 : VerifiedNonhalting4 := ⟨c4300M,
  GhostNGram.check_neverHalts c4300M c4300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4300t_closed)⟩
noncomputable def c4301M : Machine 4 := unpackMachine4 537452477
noncomputable def c4301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd00c8f0c00c40f10030c0c00c0c303cc030c
noncomputable def c4301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c30e030ccc3c3c83f20ccb33203cb3f2
noncomputable def c4301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4301tl c4301tr
noncomputable def c4301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4301t⟩
theorem c4301tl_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301tl.values = true := by
  decide +kernel
theorem c4301tr_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301tr.values = true := by
  decide +kernel
theorem c4301t_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4301tl c4301tr (by decide +kernel) c4301tl_closed c4301tr_closed
noncomputable def c4301 : VerifiedNonhalting4 := ⟨c4301M,
  GhostNGram.check_neverHalts c4301M c4301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4301t_closed)⟩
noncomputable def c4302M : Machine 4 := unpackMachine4 537460477
noncomputable def c4302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c4302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4f3103c70f1c0c4c313330fcc00c4331
noncomputable def c4302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c4302tll c4302tlr
noncomputable def c4302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cdcf34fcd03370cdc03430dcc34ccd
noncomputable def c4302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c33b3ce330c30ec3cb3f2c03b30e
noncomputable def c4302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4302trl c4302trr
noncomputable def c4302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c4302tl c4302tr
noncomputable def c4302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4302t⟩
theorem c4302tll_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tll.values = true := by
  decide +kernel
theorem c4302tlr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tlr.values = true := by
  decide +kernel
theorem c4302tl_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c4302tll c4302tlr (by decide +kernel) c4302tll_closed c4302tlr_closed
theorem c4302trl_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302trl.values = true := by
  decide +kernel
theorem c4302trr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302trr.values = true := by
  decide +kernel
theorem c4302tr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4302trl c4302trr (by decide +kernel) c4302trl_closed c4302trr_closed
theorem c4302t_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c4302tl c4302tr (by decide +kernel) c4302tl_closed c4302tr_closed
noncomputable def c4302 : VerifiedNonhalting4 := ⟨c4302M,
  GhostNGram.check_neverHalts c4302M c4302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4302t_closed)⟩
noncomputable def c4303M : Machine 4 := unpackMachine4 537468477
noncomputable def c4303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c30e330f3f2cccb0f200380cd00c40f1303003030c0f303c33032
noncomputable def c4303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4303t⟩
theorem c4303t_closed : every (GhostNGram.checkLocal c4303M c4303S 1) c4303t.values = true := by
  decide +kernel
noncomputable def c4303 : VerifiedNonhalting4 := ⟨c4303M,
  GhostNGram.check_neverHalts c4303M c4303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4303t_closed)⟩
noncomputable def c4304M : Machine 4 := unpackMachine4 537492477
noncomputable def c4304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c30e330f0f2c0cb332cfc80f13c300313cc003030c033030300cd
noncomputable def c4304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4304t⟩
theorem c4304t_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304t.values = true := by
  decide +kernel
noncomputable def c4304 : VerifiedNonhalting4 := ⟨c4304M,
  GhostNGram.check_neverHalts c4304M c4304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4304t_closed)⟩
noncomputable def c4305M : Machine 4 := unpackMachine4 537500477
noncomputable def c4305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c4cf000c0c303cc0ff0
noncomputable def c4305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cfc830e330f33203343cdc0cb0f2
noncomputable def c4305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4305tl c4305tr
noncomputable def c4305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4305t⟩
theorem c4305tl_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305tl.values = true := by
  decide +kernel
theorem c4305tr_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305tr.values = true := by
  decide +kernel
theorem c4305t_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4305tl c4305tr (by decide +kernel) c4305tl_closed c4305tr_closed
noncomputable def c4305 : VerifiedNonhalting4 := ⟨c4305M,
  GhostNGram.check_neverHalts c4305M c4305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4305t_closed)⟩
noncomputable def c4306M : Machine 4 := unpackMachine4 537508477
noncomputable def c4306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c0c00c0c303cc0f0c
noncomputable def c4306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f3f20ccb332c3c830e
noncomputable def c4306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4306tl c4306tr
noncomputable def c4306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4306t⟩
theorem c4306tl_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306tl.values = true := by
  decide +kernel
theorem c4306tr_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306tr.values = true := by
  decide +kernel
theorem c4306t_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4306tl c4306tr (by decide +kernel) c4306tl_closed c4306tr_closed
noncomputable def c4306 : VerifiedNonhalting4 := ⟨c4306M,
  GhostNGram.check_neverHalts c4306M c4306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4306t_closed)⟩
noncomputable def c4307M : Machine 4 := unpackMachine4 537516477
noncomputable def c4307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f10334c0c00c0c303cc0f0c
noncomputable def c4307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30c0c0c3330f3f20ccb332c3c830e
noncomputable def c4307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4307tl c4307tr
noncomputable def c4307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4307t⟩
theorem c4307tl_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307tl.values = true := by
  decide +kernel
theorem c4307tr_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307tr.values = true := by
  decide +kernel
theorem c4307t_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4307tl c4307tr (by decide +kernel) c4307tl_closed c4307tr_closed
noncomputable def c4307 : VerifiedNonhalting4 := ⟨c4307M,
  GhostNGram.check_neverHalts c4307M c4307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4307t_closed)⟩
noncomputable def c4308M : Machine 4 := unpackMachine4 537532477
noncomputable def c4308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30c38cc3c3cb032cccb3f203c4f0c00c4f3000c0c3030300fd
noncomputable def c4308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4308t⟩
theorem c4308t_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308t.values = true := by
  decide +kernel
noncomputable def c4308 : VerifiedNonhalting4 := ⟨c4308M,
  GhostNGram.check_neverHalts c4308M c4308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4308t_closed)⟩
noncomputable def c4309M : Machine 4 := unpackMachine4 537540477
noncomputable def c4309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33ff03033c0c3cc3f3000c0c30f0c3cf0
noncomputable def c4309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40f1f3c7ff1f0c4f31ff3003130c7f31
noncomputable def c4309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4309tll c4309tlr
noncomputable def c4309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcbffdc0cb33233f7cfd3cf7f3d03f4ffd
noncomputable def c4309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fc3b0ce0c3b30e3c3b3ce
noncomputable def c4309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4309trl c4309trr
noncomputable def c4309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4309tl c4309tr
noncomputable def c4309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4309t⟩
theorem c4309tll_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tll.values = true := by
  decide +kernel
theorem c4309tlr_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tlr.values = true := by
  decide +kernel
theorem c4309tl_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4309tll c4309tlr (by decide +kernel) c4309tll_closed c4309tlr_closed
theorem c4309trl_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309trl.values = true := by
  decide +kernel
theorem c4309trr_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309trr.values = true := by
  decide +kernel
theorem c4309tr_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4309trl c4309trr (by decide +kernel) c4309trl_closed c4309trr_closed
theorem c4309t_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4309tl c4309tr (by decide +kernel) c4309tl_closed c4309tr_closed
noncomputable def c4309 : VerifiedNonhalting4 := ⟨c4309M,
  GhostNGram.check_neverHalts c4309M c4309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4309t_closed)⟩
noncomputable def c4310M : Machine 4 := unpackMachine4 537572477
noncomputable def c4310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c4310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc43cc3030f0c3330fcc
noncomputable def c4310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c4310tll c4310tlr
noncomputable def c4310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3c83fd0fc40fd33f4ffd
noncomputable def c4310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3ce330f0ce0c3b30e03383ce
noncomputable def c4310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4310trl c4310trr
noncomputable def c4310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4310tl c4310tr
noncomputable def c4310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4310t⟩
theorem c4310tll_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tll.values = true := by
  decide +kernel
theorem c4310tlr_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tlr.values = true := by
  decide +kernel
theorem c4310tl_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c4310tll c4310tlr (by decide +kernel) c4310tll_closed c4310tlr_closed
theorem c4310trl_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310trl.values = true := by
  decide +kernel
theorem c4310trr_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310trr.values = true := by
  decide +kernel
theorem c4310tr_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4310trl c4310trr (by decide +kernel) c4310trl_closed c4310trr_closed
theorem c4310t_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4310tl c4310tr (by decide +kernel) c4310tl_closed c4310tr_closed
noncomputable def c4310 : VerifiedNonhalting4 := ⟨c4310M,
  GhostNGram.check_neverHalts c4310M c4310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4310t_closed)⟩
noncomputable def c4311M : Machine 4 := unpackMachine4 537580477
noncomputable def c4311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf130c4f313f30f0c3330031ffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c4311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3cf38cc3cc3b00e0c3b0cec3cb032ccc83fd03f4cfd3ff73f2
noncomputable def c4311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4311tl c4311tr
noncomputable def c4311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4311t⟩
theorem c4311tl_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311tl.values = true := by
  decide +kernel
theorem c4311tr_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311tr.values = true := by
  decide +kernel
theorem c4311t_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4311tl c4311tr (by decide +kernel) c4311tl_closed c4311tr_closed
noncomputable def c4311 : VerifiedNonhalting4 := ⟨c4311M,
  GhostNGram.check_neverHalts c4311M c4311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4311t_closed)⟩
noncomputable def c4312M : Machine 4 := unpackMachine4 537588477
noncomputable def c4312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f103f4c0c00c0c303cc0f0c
noncomputable def c4312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0f3f2cccb0f20fc830e
noncomputable def c4312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4312tl c4312tr
noncomputable def c4312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4312t⟩
theorem c4312tl_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312tl.values = true := by
  decide +kernel
theorem c4312tr_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312tr.values = true := by
  decide +kernel
theorem c4312t_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4312tl c4312tr (by decide +kernel) c4312tl_closed c4312tr_closed
noncomputable def c4312 : VerifiedNonhalting4 := ⟨c4312M,
  GhostNGram.check_neverHalts c4312M c4312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4312t_closed)⟩
noncomputable def c4313M : Machine 4 := unpackMachine4 537596477
noncomputable def c4313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f103f4c0c00c0c303cc0f0c
noncomputable def c4313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c30ecccb0f2cfc80c3
noncomputable def c4313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4313tl c4313tr
noncomputable def c4313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4313t⟩
theorem c4313tl_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tl.values = true := by
  decide +kernel
theorem c4313tr_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tr.values = true := by
  decide +kernel
theorem c4313t_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4313tl c4313tr (by decide +kernel) c4313tl_closed c4313tr_closed
noncomputable def c4313 : VerifiedNonhalting4 := ⟨c4313M,
  GhostNGram.check_neverHalts c4313M c4313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4313t_closed)⟩
noncomputable def c4314M : Machine 4 := unpackMachine4 540644477
noncomputable def c4314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30c3b0f2cfc80c30cc8032c0c8f0c00c0c0c03c7332
noncomputable def c4314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4314t⟩
theorem c4314t_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314t.values = true := by
  decide +kernel
noncomputable def c4314 : VerifiedNonhalting4 := ⟨c4314M,
  GhostNGram.check_neverHalts c4314M c4314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4314t_closed)⟩
noncomputable def c4315M : Machine 4 := unpackMachine4 543844477
noncomputable def c4315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3030ccc30c3b0f2cfc80030cc8032c0c8f0c00c0c0c03c7332
noncomputable def c4315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4315t⟩
theorem c4315t_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315t.values = true := by
  decide +kernel
noncomputable def c4315 : VerifiedNonhalting4 := ⟨c4315M,
  GhostNGram.check_neverHalts c4315M c4315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4315t_closed)⟩
noncomputable def c4316M : Machine 4 := unpackMachine4 550252477
noncomputable def c4316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c03000cc033303cf0000c030300c3c0000c
noncomputable def c4316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300cf800c30c30c033200f340032300c8003e
noncomputable def c4316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4316tl c4316tr
noncomputable def c4316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c4316t⟩
theorem c4316tl_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316tl.values = true := by
  decide +kernel
theorem c4316tr_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316tr.values = true := by
  decide +kernel
theorem c4316t_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4316tl c4316tr (by decide +kernel) c4316tl_closed c4316tr_closed
noncomputable def c4316 : VerifiedNonhalting4 := ⟨c4316M,
  GhostNGram.check_neverHalts c4316M c4316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4316t_closed)⟩
noncomputable def c4317M : Machine 4 := unpackMachine4 550260477
noncomputable def c4317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8cc303343cdc0c803103c4cf000c0c30303000d
noncomputable def c4317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4317t⟩
theorem c4317t_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317t.values = true := by
  decide +kernel
noncomputable def c4317 : VerifiedNonhalting4 := ⟨c4317M,
  GhostNGram.check_neverHalts c4317M c4317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4317t_closed)⟩
noncomputable def c4318M : Machine 4 := unpackMachine4 550268477
noncomputable def c4318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0c833e03f80f100c0cf030303cd
noncomputable def c4318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4318t⟩
theorem c4318t_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318t.values = true := by
  decide +kernel
noncomputable def c4318 : VerifiedNonhalting4 := ⟨c4318M,
  GhostNGram.check_neverHalts c4318M c4318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4318t_closed)⟩
noncomputable def c4319M : Machine 4 := unpackMachine4 550292477
noncomputable def c4319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30cf8cc3c3cb032cccb3f203c4c0c3c30cf000c03303fc03cd
noncomputable def c4319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4319t⟩
theorem c4319t_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319t.values = true := by
  decide +kernel
noncomputable def c4319 : VerifiedNonhalting4 := ⟨c4319M,
  GhostNGram.check_neverHalts c4319M c4319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4319t_closed)⟩
noncomputable def c4320M : Machine 4 := unpackMachine4 550300477
noncomputable def c4320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c3cdc0c833e303033100c0cf03fc00f1
noncomputable def c4320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4320t⟩
theorem c4320t_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320t.values = true := by
  decide +kernel
noncomputable def c4320 : VerifiedNonhalting4 := ⟨c4320M,
  GhostNGram.check_neverHalts c4320M c4320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4320t_closed)⟩
noncomputable def c4321M : Machine 4 := unpackMachine4 550308477
noncomputable def c4321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c0c3330f3f2cccb0f20cfb03203c43cd303003033c0ff03c30332
noncomputable def c4321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4321t⟩
theorem c4321t_closed : every (GhostNGram.checkLocal c4321M c4321S 1) c4321t.values = true := by
  decide +kernel
noncomputable def c4321 : VerifiedNonhalting4 := ⟨c4321M,
  GhostNGram.check_neverHalts c4321M c4321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4321t_closed)⟩
noncomputable def c4322M : Machine 4 := unpackMachine4 550316477
noncomputable def c4322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203c43cd00c8c0c00c0cf03fc0f0c
noncomputable def c4322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330c33ecccb0f2cfc8303
noncomputable def c4322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4322tl c4322tr
noncomputable def c4322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4322t⟩
theorem c4322tl_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322tl.values = true := by
  decide +kernel
theorem c4322tr_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322tr.values = true := by
  decide +kernel
theorem c4322t_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4322tl c4322tr (by decide +kernel) c4322tl_closed c4322tr_closed
noncomputable def c4322 : VerifiedNonhalting4 := ⟨c4322M,
  GhostNGram.check_neverHalts c4322M c4322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4322t_closed)⟩
noncomputable def c4323M : Machine 4 := unpackMachine4 550332477
noncomputable def c4323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c33eccfb0320ff73fdc0f80fd03c70f1303003030c0cf033330fd
noncomputable def c4323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4323t⟩
theorem c4323t_closed : every (GhostNGram.checkLocal c4323M c4323S 1) c4323t.values = true := by
  decide +kernel
noncomputable def c4323 : VerifiedNonhalting4 := ⟨c4323M,
  GhostNGram.check_neverHalts c4323M c4323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4323t_closed)⟩
noncomputable def c4324M : Machine 4 := unpackMachine4 550340477
noncomputable def c4324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c0c
noncomputable def c4324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbf3e330f0320ff4ffdfff433e
noncomputable def c4324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4324tl c4324tr
noncomputable def c4324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4324t⟩
theorem c4324tl_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324tl.values = true := by
  decide +kernel
theorem c4324tr_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324tr.values = true := by
  decide +kernel
theorem c4324t_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4324tl c4324tr (by decide +kernel) c4324tl_closed c4324tr_closed
noncomputable def c4324 : VerifiedNonhalting4 := ⟨c4324M,
  GhostNGram.check_neverHalts c4324M c4324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4324t_closed)⟩
noncomputable def c4325M : Machine 4 := unpackMachine4 550348477
noncomputable def c4325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff4c0c00c0cf0f3c3c0c
noncomputable def c4325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fcfe330ff3ec0c833e3cf8cfe
noncomputable def c4325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4325tl c4325tr
noncomputable def c4325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4325t⟩
theorem c4325tl_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325tl.values = true := by
  decide +kernel
theorem c4325tr_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325tr.values = true := by
  decide +kernel
theorem c4325t_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4325tl c4325tr (by decide +kernel) c4325tl_closed c4325tr_closed
noncomputable def c4325 : VerifiedNonhalting4 := ⟨c4325M,
  GhostNGram.check_neverHalts c4325M c4325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4325t_closed)⟩
noncomputable def c4326M : Machine 4 := unpackMachine4 550372477
noncomputable def c4326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c4326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4fccf3303cccf33fcc
noncomputable def c4326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4326tll c4326tlr
noncomputable def c4326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0c83fdffc40fdc3f73fd
noncomputable def c4326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc30ffb3fe330c0feccf8f3efcfb0fe
noncomputable def c4326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4326trl c4326trr
noncomputable def c4326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4326tl c4326tr
noncomputable def c4326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4326t⟩
theorem c4326tll_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tll.values = true := by
  decide +kernel
theorem c4326tlr_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tlr.values = true := by
  decide +kernel
theorem c4326tl_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4326tll c4326tlr (by decide +kernel) c4326tll_closed c4326tlr_closed
theorem c4326trl_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326trl.values = true := by
  decide +kernel
theorem c4326trr_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326trr.values = true := by
  decide +kernel
theorem c4326tr_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4326trl c4326trr (by decide +kernel) c4326trl_closed c4326trr_closed
theorem c4326t_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4326tl c4326tr (by decide +kernel) c4326tl_closed c4326tr_closed
noncomputable def c4326 : VerifiedNonhalting4 := ⟨c4326M,
  GhostNGram.check_neverHalts c4326M c4326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4326t_closed)⟩
noncomputable def c4327M : Machine 4 := unpackMachine4 550380477
noncomputable def c4327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f13f33fccc3c4cccffc0c0cf3c003030c0cf03fc3ccc
noncomputable def c4327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f3fe330ff3eccf8f3ec3fb03efff7032cff40fdc3f43fd3ff433e
noncomputable def c4327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4327tl c4327tr
noncomputable def c4327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4327t⟩
theorem c4327tl_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327tl.values = true := by
  decide +kernel
theorem c4327tr_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327tr.values = true := by
  decide +kernel
theorem c4327t_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4327tl c4327tr (by decide +kernel) c4327tl_closed c4327tr_closed
noncomputable def c4327 : VerifiedNonhalting4 := ⟨c4327M,
  GhostNGram.check_neverHalts c4327M c4327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4327t_closed)⟩
noncomputable def c4328M : Machine 4 := unpackMachine4 550388477
noncomputable def c4328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43fdc0c8c0c00c0cf03fc0f0c
noncomputable def c4328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c33ec3c83f2cfc80c3
noncomputable def c4328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4328tl c4328tr
noncomputable def c4328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4328t⟩
theorem c4328tl_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328tl.values = true := by
  decide +kernel
theorem c4328tr_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328tr.values = true := by
  decide +kernel
theorem c4328t_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4328tl c4328tr (by decide +kernel) c4328tl_closed c4328tr_closed
noncomputable def c4328 : VerifiedNonhalting4 := ⟨c4328M,
  GhostNGram.check_neverHalts c4328M c4328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4328t_closed)⟩
noncomputable def c4329M : Machine 4 := unpackMachine4 550396477
noncomputable def c4329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10ff4c0c00c0cf03fc0f0c
noncomputable def c4329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c33ecccb0f2cfc80c3
noncomputable def c4329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4329tl c4329tr
noncomputable def c4329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4329t⟩
theorem c4329tl_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329tl.values = true := by
  decide +kernel
theorem c4329tr_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329tr.values = true := by
  decide +kernel
theorem c4329t_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4329tl c4329tr (by decide +kernel) c4329tl_closed c4329tr_closed
noncomputable def c4329 : VerifiedNonhalting4 := ⟨c4329M,
  GhostNGram.check_neverHalts c4329M c4329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4329t_closed)⟩
noncomputable def c4330M : Machine 4 := unpackMachine4 553444477
noncomputable def c4330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc30cf8f3efcf8cf1f3c7c0c00c0c0c03c7032
noncomputable def c4330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4330t⟩
theorem c4330t_closed : every (GhostNGram.checkLocal c4330M c4330S 1) c4330t.values = true := by
  decide +kernel
noncomputable def c4330 : VerifiedNonhalting4 := ⟨c4330M,
  GhostNGram.check_neverHalts c4330M c4330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4330t_closed)⟩
noncomputable def c4331M : Machine 4 := unpackMachine4 8236644477
noncomputable def c4331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc33fc8cf2cfc833eccc80f1c0c8c0c00c03303c330f2
noncomputable def c4331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4331t⟩
theorem c4331t_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331t.values = true := by
  decide +kernel
noncomputable def c4331 : VerifiedNonhalting4 := ⟨c4331M,
  GhostNGram.check_neverHalts c4331M c4331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4331t_closed)⟩
noncomputable def c4332M : Machine 4 := unpackMachine4 21036644477
noncomputable def c4332tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85de0000e0800000ea69601500000e0800000032810001598ca06ef78000382bc2003ce170a8b80f383c842003ce170002800040c000000006000001eb3180000a7acd03117800f385c
noncomputable def c4332tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x210b80079bfbc2e001e6fc00000f59b72a2e001df58002800752345de001e6fef080007bce45e0001ef380068007aaa842e0001e7af0b800079e8420001ef3805400f5bce
noncomputable def c4332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1200309143454) c4332tl c4332tr
noncomputable def c4332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7acc0038000), (unpackWindows 10 3 5 0x2f0bc2172a2e8bc2f08421045de02a00028000), c4332t⟩
theorem c4332tl_closed : every (GhostNGram.checkLocal c4332M c4332S 2) c4332tl.values = true := by
  decide +kernel
theorem c4332tr_closed : every (GhostNGram.checkLocal c4332M c4332S 2) c4332tr.values = true := by
  decide +kernel
theorem c4332t_closed : every (GhostNGram.checkLocal c4332M c4332S 2) c4332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1200309143454) c4332tl c4332tr (by decide +kernel) c4332tl_closed c4332tr_closed
noncomputable def c4332 : VerifiedNonhalting4 := ⟨c4332M,
  GhostNGram.check_neverHalts c4332M c4332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4332t_closed)⟩
noncomputable def c4333M : Machine 4 := unpackMachine4 559844477
noncomputable def c4333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xcf8cc303c40303033032
noncomputable def c4333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4333t⟩
theorem c4333t_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333t.values = true := by
  decide +kernel
noncomputable def c4333 : VerifiedNonhalting4 := ⟨c4333M,
  GhostNGram.check_neverHalts c4333M c4333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4333t_closed)⟩
noncomputable def c4334M : Machine 4 := unpackMachine4 566252477
noncomputable def c4334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc43cd3f30ccc0f300f13c30ff03030cf000c00f00fc00cc
noncomputable def c4334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c3fe03fb0fecffb03e0cfb3f2cccb0f200fb33e
noncomputable def c4334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4334tl c4334tr
noncomputable def c4334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4334t⟩
theorem c4334tl_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tl.values = true := by
  decide +kernel
theorem c4334tr_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tr.values = true := by
  decide +kernel
theorem c4334t_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4334tl c4334tr (by decide +kernel) c4334tl_closed c4334tr_closed
noncomputable def c4334 : VerifiedNonhalting4 := ⟨c4334M,
  GhostNGram.check_neverHalts c4334M c4334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4334t_closed)⟩
noncomputable def c4335M : Machine 4 := unpackMachine4 566260477
noncomputable def c4335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f100c4ccc3f303313030cf03fc0f3000c0c3003c0f0c
noncomputable def c4335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c3f833eccfb3fecfcb332c3c83cd0c340cdc0cb03e
noncomputable def c4335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c4335tl c4335tr
noncomputable def c4335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4335t⟩
theorem c4335tl_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335tl.values = true := by
  decide +kernel
theorem c4335tr_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335tr.values = true := by
  decide +kernel
theorem c4335t_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c4335tl c4335tr (by decide +kernel) c4335tl_closed c4335tr_closed
noncomputable def c4335 : VerifiedNonhalting4 := ⟨c4335M,
  GhostNGram.check_neverHalts c4335M c4335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4335t_closed)⟩
noncomputable def c4336M : Machine 4 := unpackMachine4 566268477
noncomputable def c4336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43cd3330fcc03c4ff03030cf000c00f00fc0f0c
noncomputable def c4336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c3f83fecff833eccfb3f2cccb0f2c0f80fe
noncomputable def c4336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4336tl c4336tr
noncomputable def c4336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4336t⟩
theorem c4336tl_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336tl.values = true := by
  decide +kernel
theorem c4336tr_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336tr.values = true := by
  decide +kernel
theorem c4336t_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4336tl c4336tr (by decide +kernel) c4336tl_closed c4336tr_closed
noncomputable def c4336 : VerifiedNonhalting4 := ⟨c4336M,
  GhostNGram.check_neverHalts c4336M c4336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4336t_closed)⟩
noncomputable def c4337M : Machine 4 := unpackMachine4 566292477
noncomputable def c4337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc33c0ff000c033003c0c0c
noncomputable def c4337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f33ec3fb3fecfcb03ec0cb332c3c833e
noncomputable def c4337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4337tl c4337tr
noncomputable def c4337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4337t⟩
theorem c4337tl_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337tl.values = true := by
  decide +kernel
theorem c4337tr_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337tr.values = true := by
  decide +kernel
theorem c4337t_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4337tl c4337tr (by decide +kernel) c4337tl_closed c4337tr_closed
noncomputable def c4337 : VerifiedNonhalting4 := ⟨c4337M,
  GhostNGram.check_neverHalts c4337M c4337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4337t_closed)⟩
noncomputable def c4338M : Machine 4 := unpackMachine4 566300477
noncomputable def c4338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ccc3f303313fc0c0c00c00f033c0f0c
noncomputable def c4338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f33ec3fb3fecfcb03ec0cb332c3c833e
noncomputable def c4338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4338tl c4338tr
noncomputable def c4338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4338t⟩
theorem c4338tl_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338tl.values = true := by
  decide +kernel
theorem c4338tr_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338tr.values = true := by
  decide +kernel
theorem c4338t_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4338tl c4338tr (by decide +kernel) c4338tl_closed c4338tr_closed
noncomputable def c4338 : VerifiedNonhalting4 := ⟨c4338M,
  GhostNGram.check_neverHalts c4338M c4338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4338t_closed)⟩
noncomputable def c4339M : Machine 4 := unpackMachine4 566308477
noncomputable def c4339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c4339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0fecff80c3c0f833ecccb0f2cfcb33e
noncomputable def c4339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4339tl c4339tr
noncomputable def c4339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4339t⟩
theorem c4339tl_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339tl.values = true := by
  decide +kernel
theorem c4339tr_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339tr.values = true := by
  decide +kernel
theorem c4339t_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4339tl c4339tr (by decide +kernel) c4339tl_closed c4339tr_closed
noncomputable def c4339 : VerifiedNonhalting4 := ⟨c4339M,
  GhostNGram.check_neverHalts c4339M c4339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4339t_closed)⟩
noncomputable def c4340M : Machine 4 := unpackMachine4 566316477
noncomputable def c4340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c4340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3cff8303030c33eccfb3f2cccb0f2c0fb0fe
noncomputable def c4340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4340tl c4340tr
noncomputable def c4340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4340t⟩
theorem c4340tl_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340tl.values = true := by
  decide +kernel
theorem c4340tr_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340tr.values = true := by
  decide +kernel
theorem c4340t_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4340tl c4340tr (by decide +kernel) c4340tl_closed c4340tr_closed
noncomputable def c4340 : VerifiedNonhalting4 := ⟨c4340M,
  GhostNGram.check_neverHalts c4340M c4340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4340t_closed)⟩
noncomputable def c4341M : Machine 4 := unpackMachine4 566332477
noncomputable def c4341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff4ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c4341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0fecff8cc3c0f833ecccb0f2cfcb33e
noncomputable def c4341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4341tl c4341tr
noncomputable def c4341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4341t⟩
theorem c4341tl_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341tl.values = true := by
  decide +kernel
theorem c4341tr_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341tr.values = true := by
  decide +kernel
theorem c4341t_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4341tl c4341tr (by decide +kernel) c4341tl_closed c4341tr_closed
noncomputable def c4341 : VerifiedNonhalting4 := ⟨c4341M,
  GhostNGram.check_neverHalts c4341M c4341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4341t_closed)⟩
noncomputable def c4342M : Machine 4 := unpackMachine4 566340477
noncomputable def c4342tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c3c30ff0ffc0c0c03c0cf000c3c30fcc3cf0
noncomputable def c4342tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf13f33fcc0330cccf333c31
noncomputable def c4342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c4342tll c4342tlr
noncomputable def c4342trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200fb032cccb0f20ff4ffdfcf4cfdf3f7ffd
noncomputable def c4342trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fcfb0fe0cfb33e3cfb3fe
noncomputable def c4342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4342trl c4342trr
noncomputable def c4342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4342tl c4342tr
noncomputable def c4342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4342t⟩
theorem c4342tll_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tll.values = true := by
  decide +kernel
theorem c4342tlr_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tlr.values = true := by
  decide +kernel
theorem c4342tl_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c4342tll c4342tlr (by decide +kernel) c4342tll_closed c4342tlr_closed
theorem c4342trl_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342trl.values = true := by
  decide +kernel
theorem c4342trr_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342trr.values = true := by
  decide +kernel
theorem c4342tr_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4342trl c4342trr (by decide +kernel) c4342trl_closed c4342trr_closed
theorem c4342t_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4342tl c4342tr (by decide +kernel) c4342tl_closed c4342tr_closed
noncomputable def c4342 : VerifiedNonhalting4 := ⟨c4342M,
  GhostNGram.check_neverHalts c4342M c4342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4342t_closed)⟩
noncomputable def c4343M : Machine 4 := unpackMachine4 566348477
noncomputable def c4343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff703203c43cc3f303f13c30ff03030cf000c00f00fc0ccc
noncomputable def c4343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f3fe33f83fe3ffb33e03fb03ec3cb3f20cfb0fe
noncomputable def c4343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4343tl c4343tr
noncomputable def c4343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4343t⟩
theorem c4343tl_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343tl.values = true := by
  decide +kernel
theorem c4343tr_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343tr.values = true := by
  decide +kernel
theorem c4343t_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4343tl c4343tr (by decide +kernel) c4343tl_closed c4343tr_closed
noncomputable def c4343 : VerifiedNonhalting4 := ⟨c4343M,
  GhostNGram.check_neverHalts c4343M c4343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4343t_closed)⟩
noncomputable def c4344M : Machine 4 := unpackMachine4 566372477
noncomputable def c4344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc0fc0ff000c00f033c0c0c
noncomputable def c4344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f33ec3fb3fecfcb03ec0cb332c3c833e
noncomputable def c4344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4344tl c4344tr
noncomputable def c4344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4344t⟩
theorem c4344tl_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344tl.values = true := by
  decide +kernel
theorem c4344tr_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344tr.values = true := by
  decide +kernel
theorem c4344t_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4344tl c4344tr (by decide +kernel) c4344tl_closed c4344tr_closed
noncomputable def c4344 : VerifiedNonhalting4 := ⟨c4344M,
  GhostNGram.check_neverHalts c4344M c4344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4344t_closed)⟩
noncomputable def c4345M : Machine 4 := unpackMachine4 566380477
noncomputable def c4345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff4ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c4345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0fecff8cc3c0f833ecccb0f2cfcb33e
noncomputable def c4345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4345tl c4345tr
noncomputable def c4345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4345t⟩
theorem c4345tl_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345tl.values = true := by
  decide +kernel
theorem c4345tr_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345tr.values = true := by
  decide +kernel
theorem c4345t_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4345tl c4345tr (by decide +kernel) c4345tl_closed c4345tr_closed
noncomputable def c4345 : VerifiedNonhalting4 := ⟨c4345M,
  GhostNGram.check_neverHalts c4345M c4345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4345t_closed)⟩
noncomputable def c4346M : Machine 4 := unpackMachine4 566388477
noncomputable def c4346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc83f13f300f10ff4c0c3c30cf000c00f03fc0ccc
noncomputable def c4346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3cff80c3330c33eccfb3f2c3c83f2c0fb0fe
noncomputable def c4346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4346tl c4346tr
noncomputable def c4346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4346t⟩
theorem c4346tl_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346tl.values = true := by
  decide +kernel
theorem c4346tr_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346tr.values = true := by
  decide +kernel
theorem c4346t_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4346tl c4346tr (by decide +kernel) c4346tl_closed c4346tr_closed
noncomputable def c4346 : VerifiedNonhalting4 := ⟨c4346M,
  GhostNGram.check_neverHalts c4346M c4346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4346t_closed)⟩
noncomputable def c4347M : Machine 4 := unpackMachine4 566396477
noncomputable def c4347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c4347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3cff80c3330c33eccfb3f2cccb0f2c0fb0fe
noncomputable def c4347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4347tl c4347tr
noncomputable def c4347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4347t⟩
theorem c4347tl_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347tl.values = true := by
  decide +kernel
theorem c4347tr_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347tr.values = true := by
  decide +kernel
theorem c4347t_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4347tl c4347tr (by decide +kernel) c4347tl_closed c4347tr_closed
noncomputable def c4347 : VerifiedNonhalting4 := ⟨c4347M,
  GhostNGram.check_neverHalts c4347M c4347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4347t_closed)⟩
noncomputable def c4348M : Machine 4 := unpackMachine4 569444477
noncomputable def c4348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0f2cfc833e03c703200c0c0c3c33332
noncomputable def c4348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4348t⟩
theorem c4348t_closed : every (GhostNGram.checkLocal c4348M c4348S 1) c4348t.values = true := by
  decide +kernel
noncomputable def c4348 : VerifiedNonhalting4 := ⟨c4348M,
  GhostNGram.check_neverHalts c4348M c4348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4348t_closed)⟩
noncomputable def c4349M : Machine 4 := unpackMachine4 572644477
noncomputable def c4349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c30cfb0f2cfc80c3cccb0320cc8f0c00c0c0c03c40f2
noncomputable def c4349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4349t⟩
theorem c4349t_closed : every (GhostNGram.checkLocal c4349M c4349S 1) c4349t.values = true := by
  decide +kernel
noncomputable def c4349 : VerifiedNonhalting4 := ⟨c4349M,
  GhostNGram.check_neverHalts c4349M c4349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4349t_closed)⟩
noncomputable def c4350M : Machine 4 := unpackMachine4 575844477
noncomputable def c4350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c33ec3cb3f2030f0320cc8f0c00c0c0c03c7332
noncomputable def c4350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4350t⟩
theorem c4350t_closed : every (GhostNGram.checkLocal c4350M c4350S 1) c4350t.values = true := by
  decide +kernel
noncomputable def c4350 : VerifiedNonhalting4 := ⟨c4350M,
  GhostNGram.check_neverHalts c4350M c4350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4350t_closed)⟩
noncomputable def c4351M : Machine 4 := unpackMachine4 3139044477
noncomputable def c4351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x330c30f03c40303033032
noncomputable def c4351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4351t⟩
theorem c4351t_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351t.values = true := by
  decide +kernel
noncomputable def c4351 : VerifiedNonhalting4 := ⟨c4351M,
  GhostNGram.check_neverHalts c4351M c4351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4351t_closed)⟩
noncomputable def c4352M : Machine 4 := unpackMachine4 8259044477
noncomputable def c4352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30c3f0f2cfc8cc303c703200c0c0c3c33332
noncomputable def c4352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4352t⟩
theorem c4352t_closed : every (GhostNGram.checkLocal c4352M c4352S 1) c4352t.values = true := by
  decide +kernel
noncomputable def c4352 : VerifiedNonhalting4 := ⟨c4352M,
  GhostNGram.check_neverHalts c4352M c4352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4352t_closed)⟩
noncomputable def c4353M : Machine 4 := unpackMachine4 9539052477
noncomputable def c4353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb03200c40f10334c0c0c30f3000c0c300030f0c
noncomputable def c4353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c30f030ccc30f0f3f2000f0f2ccc80f20fc8303
noncomputable def c4353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4353tl c4353tr
noncomputable def c4353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4353t⟩
theorem c4353tl_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353tl.values = true := by
  decide +kernel
theorem c4353tr_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353tr.values = true := by
  decide +kernel
theorem c4353t_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4353tl c4353tr (by decide +kernel) c4353tl_closed c4353tr_closed
noncomputable def c4353 : VerifiedNonhalting4 := ⟨c4353M,
  GhostNGram.check_neverHalts c4353M c4353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4353t_closed)⟩
noncomputable def c4354M : Machine 4 := unpackMachine4 9539060477
noncomputable def c4354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0ccd300c830c3030c400f1000c033300c030030d
noncomputable def c4354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4354t⟩
theorem c4354t_closed : every (GhostNGram.checkLocal c4354M c4354S 2) c4354t.values = true := by
  decide +kernel
noncomputable def c4354 : VerifiedNonhalting4 := ⟨c4354M,
  GhostNGram.check_neverHalts c4354M c4354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4354t_closed)⟩
noncomputable def c4355M : Machine 4 := unpackMachine4 9539092477
noncomputable def c4355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc33f0f0f2c0cb332cfc80f13c300313cc003030c033030300cd
noncomputable def c4355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4355t⟩
theorem c4355t_closed : every (GhostNGram.checkLocal c4355M c4355S 1) c4355t.values = true := by
  decide +kernel
noncomputable def c4355 : VerifiedNonhalting4 := ⟨c4355M,
  GhostNGram.check_neverHalts c4355M c4355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4355t_closed)⟩
noncomputable def c4356M : Machine 4 := unpackMachine4 9539108477
noncomputable def c4356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f10334c0c00c0c303cc0f0c
noncomputable def c4356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f030ccc33f0c003cccb0f2cfc8303
noncomputable def c4356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4356tl c4356tr
noncomputable def c4356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4356t⟩
theorem c4356tl_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356tl.values = true := by
  decide +kernel
theorem c4356tr_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356tr.values = true := by
  decide +kernel
theorem c4356t_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4356tl c4356tr (by decide +kernel) c4356tl_closed c4356tr_closed
noncomputable def c4356 : VerifiedNonhalting4 := ⟨c4356M,
  GhostNGram.check_neverHalts c4356M c4356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4356t_closed)⟩
noncomputable def c4357M : Machine 4 := unpackMachine4 9539132477
noncomputable def c4357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330cfc3c3cb032cccb3f203c4f0c00c4f3000c0c3030300fd
noncomputable def c4357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4357t⟩
theorem c4357t_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357t.values = true := by
  decide +kernel
noncomputable def c4357 : VerifiedNonhalting4 := ⟨c4357M,
  GhostNGram.check_neverHalts c4357M c4357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4357t_closed)⟩
noncomputable def c4358M : Machine 4 := unpackMachine4 9539140477
noncomputable def c4358tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c4300cfc030f0f0000c3f0300ccc3f0f0
noncomputable def c4358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f7f03d030f400f10ccc4f331fccc4f0f1
noncomputable def c4358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c4358tll c4358tlr
noncomputable def c4358trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff433fd3cff7f0fdff0f4333d3c3f40cfd
noncomputable def c4358trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3c330f3cc3ff0c3f00c830c33c30c030f
noncomputable def c4358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4358trl c4358trr
noncomputable def c4358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c4358tl c4358tr
noncomputable def c4358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4358t⟩
theorem c4358tll_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358tll.values = true := by
  decide +kernel
theorem c4358tlr_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358tlr.values = true := by
  decide +kernel
theorem c4358tl_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c4358tll c4358tlr (by decide +kernel) c4358tll_closed c4358tlr_closed
theorem c4358trl_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358trl.values = true := by
  decide +kernel
theorem c4358trr_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358trr.values = true := by
  decide +kernel
theorem c4358tr_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4358trl c4358trr (by decide +kernel) c4358trl_closed c4358trr_closed
theorem c4358t_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c4358tl c4358tr (by decide +kernel) c4358tl_closed c4358tr_closed
noncomputable def c4358 : VerifiedNonhalting4 := ⟨c4358M,
  GhostNGram.check_neverHalts c4358M c4358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4358t_closed)⟩
noncomputable def c4359M : Machine 4 := unpackMachine4 9539188477
noncomputable def c4359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f103f4c0c00c0c303cc0f0c
noncomputable def c4359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330c3c33f0c003c3c83f2cfc8303
noncomputable def c4359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4359tl c4359tr
noncomputable def c4359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4359t⟩
theorem c4359tl_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359tl.values = true := by
  decide +kernel
theorem c4359tr_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359tr.values = true := by
  decide +kernel
theorem c4359t_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4359tl c4359tr (by decide +kernel) c4359tl_closed c4359tr_closed
noncomputable def c4359 : VerifiedNonhalting4 := ⟨c4359M,
  GhostNGram.check_neverHalts c4359M c4359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4359t_closed)⟩
noncomputable def c4360M : Machine 4 := unpackMachine4 10819044477
noncomputable def c4360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330cfc30c0f3f2000c0c3ccc8032c0c8f0c00c0c0c03c70f2
noncomputable def c4360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4360t⟩
theorem c4360t_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360t.values = true := by
  decide +kernel
noncomputable def c4360 : VerifiedNonhalting4 := ⟨c4360M,
  GhostNGram.check_neverHalts c4360M c4360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4360t_closed)⟩
noncomputable def c4361M : Machine 4 := unpackMachine4 14659060477
noncomputable def c4361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330c33f03343cdc0c803103c4cf000c0c30303000d
noncomputable def c4361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4361t⟩
theorem c4361t_closed : every (GhostNGram.checkLocal c4361M c4361S 1) c4361t.values = true := by
  decide +kernel
noncomputable def c4361 : VerifiedNonhalting4 := ⟨c4361M,
  GhostNGram.check_neverHalts c4361M c4361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4361t_closed)⟩
noncomputable def c4362M : Machine 4 := unpackMachine4 14659076477
noncomputable def c4362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c8cc30cfc0f100c0cf030303cd
noncomputable def c4362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4362t⟩
theorem c4362t_closed : every (GhostNGram.checkLocal c4362M c4362S 1) c4362t.values = true := by
  decide +kernel
noncomputable def c4362 : VerifiedNonhalting4 := ⟨c4362M,
  GhostNGram.check_neverHalts c4362M c4362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4362t_closed)⟩
noncomputable def c4363M : Machine 4 := unpackMachine4 14659092477
noncomputable def c4363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330cfc3c3cb032cccb3f203c4c0c3c30cf000c03303fc03cd
noncomputable def c4363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4363t⟩
theorem c4363t_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363t.values = true := by
  decide +kernel
noncomputable def c4363 : VerifiedNonhalting4 := ⟨c4363M,
  GhostNGram.check_neverHalts c4363M c4363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4363t_closed)⟩
noncomputable def c4364M : Machine 4 := unpackMachine4 14659108477
noncomputable def c4364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43cdc0c8c0c00c0cf03fc0f0c
noncomputable def c4364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c303c3cb3f2000c0c3
noncomputable def c4364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4364tl c4364tr
noncomputable def c4364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4364t⟩
theorem c4364tl_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364tl.values = true := by
  decide +kernel
theorem c4364tr_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364tr.values = true := by
  decide +kernel
theorem c4364t_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4364tl c4364tr (by decide +kernel) c4364tl_closed c4364tr_closed
noncomputable def c4364 : VerifiedNonhalting4 := ⟨c4364M,
  GhostNGram.check_neverHalts c4364M c4364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4364t_closed)⟩
noncomputable def c4365M : Machine 4 := unpackMachine4 14659140477
noncomputable def c4365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c0c
noncomputable def c4365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff30c33f3cff0320ff4ffdfff4cc3
noncomputable def c4365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4365tl c4365tr
noncomputable def c4365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4365t⟩
theorem c4365tl_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365tl.values = true := by
  decide +kernel
theorem c4365tr_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365tr.values = true := by
  decide +kernel
theorem c4365t_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4365tl c4365tr (by decide +kernel) c4365tl_closed c4365tr_closed
noncomputable def c4365 : VerifiedNonhalting4 := ⟨c4365M,
  GhostNGram.check_neverHalts c4365M c4365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4365t_closed)⟩
noncomputable def c4366M : Machine 4 := unpackMachine4 14659156477
noncomputable def c4366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff4c0c00c0cf0f3c3c0c
noncomputable def c4366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33fc0c8cc3f30cf3f
noncomputable def c4366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4366tl c4366tr
noncomputable def c4366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4366t⟩
theorem c4366tl_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366tl.values = true := by
  decide +kernel
theorem c4366tr_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366tr.values = true := by
  decide +kernel
theorem c4366t_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4366tl c4366tr (by decide +kernel) c4366tl_closed c4366tr_closed
noncomputable def c4366 : VerifiedNonhalting4 := ⟨c4366M,
  GhostNGram.check_neverHalts c4366M c4366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4366t_closed)⟩
noncomputable def c4367M : Machine 4 := unpackMachine4 14659188477
noncomputable def c4367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203c43fdc0c8c0c00c0cf03fc0f0c
noncomputable def c4367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c33f0c3030fcb3f2000ccc3
noncomputable def c4367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4367tl c4367tr
noncomputable def c4367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4367t⟩
theorem c4367tl_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367tl.values = true := by
  decide +kernel
theorem c4367tr_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367tr.values = true := by
  decide +kernel
theorem c4367t_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4367tl c4367tr (by decide +kernel) c4367tl_closed c4367tr_closed
noncomputable def c4367 : VerifiedNonhalting4 := ⟨c4367M,
  GhostNGram.check_neverHalts c4367M c4367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4367t_closed)⟩
noncomputable def c4368M : Machine 4 := unpackMachine4 14659196477
noncomputable def c4368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10ff4c0c00c0cf03fc0f0c
noncomputable def c4368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c33f0c303c3cb3f2000ccc3
noncomputable def c4368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4368tl c4368tr
noncomputable def c4368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4368t⟩
theorem c4368tl_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368tl.values = true := by
  decide +kernel
theorem c4368tr_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368tr.values = true := by
  decide +kernel
theorem c4368t_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4368tl c4368tr (by decide +kernel) c4368tl_closed c4368tr_closed
noncomputable def c4368 : VerifiedNonhalting4 := ⟨c4368M,
  GhostNGram.check_neverHalts c4368M c4368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4368t_closed)⟩
noncomputable def c4369M : Machine 4 := unpackMachine4 15939044477
noncomputable def c4369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f330fcc30cfccf1f3c7c0c00c0c0c03c7032
noncomputable def c4369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4369t⟩
theorem c4369t_closed : every (GhostNGram.checkLocal c4369M c4369S 1) c4369t.values = true := by
  decide +kernel
noncomputable def c4369 : VerifiedNonhalting4 := ⟨c4369M,
  GhostNGram.check_neverHalts c4369M c4369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4369t_closed)⟩
noncomputable def c4370M : Machine 4 := unpackMachine4 17254244477
noncomputable def c4370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8cf2f3c80f100c0c0cf033032
noncomputable def c4370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f330fcc30cfff3f
noncomputable def c4370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4370tl c4370tr
noncomputable def c4370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4370t⟩
theorem c4370tl_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tl.values = true := by
  decide +kernel
theorem c4370tr_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tr.values = true := by
  decide +kernel
theorem c4370t_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4370tl c4370tr (by decide +kernel) c4370tl_closed c4370tr_closed
noncomputable def c4370 : VerifiedNonhalting4 := ⟨c4370M,
  GhostNGram.check_neverHalts c4370M c4370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4370t_closed)⟩
noncomputable def c4371M : Machine 4 := unpackMachine4 21065444477
noncomputable def c4371tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc78ca04002b1f35a15ad0763e7600541d8f9d82ad0763e76000000032812ad6763d13116a800081c0156763d130002800040c000000006000001d8f180000a763d0316b59d8f44c
noncomputable def c4371tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2c03b1f5d68b00ec7d7000a001d88d6b400ecb3e000003b1e5d16a8007643015003b2cf80540000382b5600000e08a8b0007ab12ad6c7cd6856b5b1f35a15a2c001eac4ab400ecb3e
noncomputable def c4371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23003608481) c4371tl c4371tr
noncomputable def c4371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b1e03b00038000), (unpackWindows 11 3 5 0xb458a8b22d55ad655ac055ad682ad002a00028000), c4371t⟩
theorem c4371tl_closed : every (GhostNGram.checkLocal c4371M c4371S 2) c4371tl.values = true := by
  decide +kernel
theorem c4371tr_closed : every (GhostNGram.checkLocal c4371M c4371S 2) c4371tr.values = true := by
  decide +kernel
theorem c4371t_closed : every (GhostNGram.checkLocal c4371M c4371S 2) c4371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23003608481) c4371tl c4371tr (by decide +kernel) c4371tl_closed c4371tr_closed
noncomputable def c4371 : VerifiedNonhalting4 := ⟨c4371M,
  GhostNGram.check_neverHalts c4371M c4371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4371t_closed)⟩
noncomputable def c4372M : Machine 4 := unpackMachine4 21068644477
noncomputable def c4372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc0f330300c000c000f0033c03c0c
noncomputable def c4372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8c332c3cc8cc32c00c8c032c30cb0332
noncomputable def c4372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c4372tll c4372tlr
noncomputable def c4372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc30e33c38c00ec33cb03f2c3fc8cc0e
noncomputable def c4372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccfc3030fc3cc33030c30c33330cc3c3
noncomputable def c4372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c4372trl c4372trr
noncomputable def c4372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c4372tl c4372tr
noncomputable def c4372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c4372t⟩
theorem c4372tll_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tll.values = true := by
  decide +kernel
theorem c4372tlr_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tlr.values = true := by
  decide +kernel
theorem c4372tl_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c4372tll c4372tlr (by decide +kernel) c4372tll_closed c4372tlr_closed
theorem c4372trl_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372trl.values = true := by
  decide +kernel
theorem c4372trr_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372trr.values = true := by
  decide +kernel
theorem c4372tr_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c4372trl c4372trr (by decide +kernel) c4372trl_closed c4372trr_closed
theorem c4372t_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c4372tl c4372tr (by decide +kernel) c4372tl_closed c4372tr_closed
noncomputable def c4372 : VerifiedNonhalting4 := ⟨c4372M,
  GhostNGram.check_neverHalts c4372M c4372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4372t_closed)⟩
noncomputable def c4373M : Machine 4 := unpackMachine4 21071844477
noncomputable def c4373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30038cc0e330c803f1300c8c3320f3303c0c0c3300cf0000c000f00c03000f1
noncomputable def c4373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033fc330f00c30c30c3cc3c0c0ccc030f00c3003c000cc003c300cc303
noncomputable def c4373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c4373tl c4373tr
noncomputable def c4373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c4373t⟩
theorem c4373tl_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tl.values = true := by
  decide +kernel
theorem c4373tr_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tr.values = true := by
  decide +kernel
theorem c4373t_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c4373tl c4373tr (by decide +kernel) c4373tl_closed c4373tr_closed
noncomputable def c4373 : VerifiedNonhalting4 := ⟨c4373M,
  GhostNGram.check_neverHalts c4373M c4373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4373t_closed)⟩
noncomputable def c4374M : Machine 4 := unpackMachine4 21084644477
noncomputable def c4374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8fcc03c43f13030f0c00c00f00fc0ccc
noncomputable def c4374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03ff3ce330cfc3c03b30e3ccb0f2cfcb0ce
noncomputable def c4374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4374tl c4374tr
noncomputable def c4374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4374t⟩
theorem c4374tl_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374tl.values = true := by
  decide +kernel
theorem c4374tr_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374tr.values = true := by
  decide +kernel
theorem c4374t_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4374tl c4374tr (by decide +kernel) c4374tl_closed c4374tr_closed
noncomputable def c4374 : VerifiedNonhalting4 := ⟨c4374M,
  GhostNGram.check_neverHalts c4374M c4374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4374t_closed)⟩
noncomputable def c4375M : Machine 4 := unpackMachine4 21087844477
noncomputable def c4375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c80f10fc70323c30ccc00c00f03030fcc
noncomputable def c4375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0c03fcf38c03c03b30ec338f03
noncomputable def c4375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4375tl c4375tr
noncomputable def c4375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4375t⟩
theorem c4375tl_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375tl.values = true := by
  decide +kernel
theorem c4375tr_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375tr.values = true := by
  decide +kernel
theorem c4375t_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4375tl c4375tr (by decide +kernel) c4375tl_closed c4375tr_closed
noncomputable def c4375 : VerifiedNonhalting4 := ⟨c4375M,
  GhostNGram.check_neverHalts c4375M c4375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4375t_closed)⟩
noncomputable def c4376M : Machine 4 := unpackMachine4 21097444477
noncomputable def c4376tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2a001e6a510a80079a90000000ca051081d4d8548420753615000029a328101507536151159800071c85660001c70002800040c000000006000001d4d180000a7535030a881d4d854
noncomputable def c4376tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x110a80ea6cf842a03a9b3e159800753b000a001d48d159800753b2a2a03a9b3d10800eaab6842003aaad805400eaab601500000e0ab3700003822a2003aaad800000ea697
noncomputable def c4376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270561335721) c4376tl c4376tr
noncomputable def c4376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a9a03a80038000), (unpackWindows 11 3 5 0x1085510a951585668ace10822102a2002a00028000), c4376t⟩
theorem c4376tl_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376tl.values = true := by
  decide +kernel
theorem c4376tr_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376tr.values = true := by
  decide +kernel
theorem c4376t_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270561335721) c4376tl c4376tr (by decide +kernel) c4376tl_closed c4376tr_closed
noncomputable def c4376 : VerifiedNonhalting4 := ⟨c4376M,
  GhostNGram.check_neverHalts c4376M c4376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4376t_closed)⟩
noncomputable def c4377M : Machine 4 := unpackMachine4 21113444477
noncomputable def c4377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333f0c0333c0c00c00f03030f0c
noncomputable def c4377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf13f33fcc03c7cf1
noncomputable def c4377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4377tll c4377tlr
noncomputable def c4377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfc3330fcc3ff0f0fe0cfb33e00fb332c3cb3f2c0fb3fe
noncomputable def c4377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4377tl c4377tr
noncomputable def c4377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4377t⟩
theorem c4377tll_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tll.values = true := by
  decide +kernel
theorem c4377tlr_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tlr.values = true := by
  decide +kernel
theorem c4377tl_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4377tll c4377tlr (by decide +kernel) c4377tll_closed c4377tlr_closed
theorem c4377tr_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tr.values = true := by
  decide +kernel
theorem c4377t_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4377tl c4377tr (by decide +kernel) c4377tl_closed c4377tr_closed
noncomputable def c4377 : VerifiedNonhalting4 := ⟨c4377M,
  GhostNGram.check_neverHalts c4377M c4377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4377t_closed)⟩
noncomputable def c4378M : Machine 4 := unpackMachine4 21116644477
noncomputable def c4378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc8fcc03c43f13030f0c00c00f00fc0ccc
noncomputable def c4378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0fff3fe330cfc3c0fb33e33cb3f23fcb0fe
noncomputable def c4378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4378tl c4378tr
noncomputable def c4378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4378t⟩
theorem c4378tl_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378tl.values = true := by
  decide +kernel
theorem c4378tr_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378tr.values = true := by
  decide +kernel
theorem c4378t_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4378tl c4378tr (by decide +kernel) c4378tl_closed c4378tr_closed
noncomputable def c4378 : VerifiedNonhalting4 := ⟨c4378M,
  GhostNGram.check_neverHalts c4378M c4378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4378t_closed)⟩
noncomputable def c4379M : Machine 4 := unpackMachine4 21119844477
noncomputable def c4379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323f300f10fc4f0c00c00f03030ccc
noncomputable def c4379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcff8cc33f0f33ec3cb3f2c0fb0fe
noncomputable def c4379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4379tl c4379tr
noncomputable def c4379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4379t⟩
theorem c4379tl_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379tl.values = true := by
  decide +kernel
theorem c4379tr_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379tr.values = true := by
  decide +kernel
theorem c4379t_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4379tl c4379tr (by decide +kernel) c4379tl_closed c4379tr_closed
noncomputable def c4379 : VerifiedNonhalting4 := ⟨c4379M,
  GhostNGram.check_neverHalts c4379M c4379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4379t_closed)⟩
noncomputable def c4380M : Machine 4 := unpackMachine4 22339044477
noncomputable def c4380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30cff0f2cfc8cc303c703200c0c0c3c33332
noncomputable def c4380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4380t⟩
theorem c4380t_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380t.values = true := by
  decide +kernel
noncomputable def c4380 : VerifiedNonhalting4 := ⟨c4380M,
  GhostNGram.check_neverHalts c4380M c4380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4380t_closed)⟩
noncomputable def c4381M : Machine 4 := unpackMachine4 23619044477
noncomputable def c4381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0cfc30c0f3f2000ccc303cb032ccc8f0c00c0c0c03c70f2
noncomputable def c4381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4381t⟩
theorem c4381t_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381t.values = true := by
  decide +kernel
noncomputable def c4381 : VerifiedNonhalting4 := ⟨c4381M,
  GhostNGram.check_neverHalts c4381M c4381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4381t_closed)⟩
noncomputable def c4382M : Machine 4 := unpackMachine4 783908477
noncomputable def c4382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4c0df034c3100c3c3030300f1
noncomputable def c4382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300cf03303cc30e003b00e303b30e
noncomputable def c4382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4382tl c4382tr
noncomputable def c4382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4382t⟩
theorem c4382tl_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382tl.values = true := by
  decide +kernel
theorem c4382tr_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382tr.values = true := by
  decide +kernel
theorem c4382t_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4382tl c4382tr (by decide +kernel) c4382tl_closed c4382tr_closed
noncomputable def c4382 : VerifiedNonhalting4 := ⟨c4382M,
  GhostNGram.check_neverHalts c4382M c4382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4382t_closed)⟩
noncomputable def c4383M : Machine 4 := unpackMachine4 790308477
noncomputable def c4383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf3c0c800e3038c0df034c0c00c000c03c4032
noncomputable def c4383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4383t⟩
theorem c4383t_closed : every (GhostNGram.checkLocal c4383M c4383S 1) c4383t.values = true := by
  decide +kernel
noncomputable def c4383 : VerifiedNonhalting4 := ⟨c4383M,
  GhostNGram.check_neverHalts c4383M c4383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4383t_closed)⟩
noncomputable def c4384M : Machine 4 := unpackMachine4 793508477
noncomputable def c4384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d0034c0df034f0c00c4f3000c0c3030300f1
noncomputable def c4384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33038f0e03cf332c3cb032f3340320cc800e
noncomputable def c4384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4384tl c4384tr
noncomputable def c4384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4384t⟩
theorem c4384tl_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384tl.values = true := by
  decide +kernel
theorem c4384tr_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384tr.values = true := by
  decide +kernel
theorem c4384t_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4384tl c4384tr (by decide +kernel) c4384tl_closed c4384tr_closed
noncomputable def c4384 : VerifiedNonhalting4 := ⟨c4384M,
  GhostNGram.check_neverHalts c4384M c4384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4384t_closed)⟩
noncomputable def c4385M : Machine 4 := unpackMachine4 796708477
noncomputable def c4385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cf0320038c0e3037c0d00c0c0c03c4032
noncomputable def c4385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4385t⟩
theorem c4385t_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385t.values = true := by
  decide +kernel
noncomputable def c4385 : VerifiedNonhalting4 := ⟨c4385M,
  GhostNGram.check_neverHalts c4385M c4385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4385t_closed)⟩
noncomputable def c4386M : Machine 4 := unpackMachine4 806308477
noncomputable def c4386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c4386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334f0dfc34c0d3030f0c03c7c0d
noncomputable def c4386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c4386tll c4386tlr
noncomputable def c4386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0f333cc33e00f8c3e3cfb0f20ccb332ff37ccd0f34fcdc0cb3f2
noncomputable def c4386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4386tl c4386tr
noncomputable def c4386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4386t⟩
theorem c4386tll_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tll.values = true := by
  decide +kernel
theorem c4386tlr_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tlr.values = true := by
  decide +kernel
theorem c4386tl_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c4386tll c4386tlr (by decide +kernel) c4386tll_closed c4386tlr_closed
theorem c4386tr_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tr.values = true := by
  decide +kernel
theorem c4386t_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4386tl c4386tr (by decide +kernel) c4386tl_closed c4386tr_closed
noncomputable def c4386 : VerifiedNonhalting4 := ⟨c4386M,
  GhostNGram.check_neverHalts c4386M c4386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4386t_closed)⟩
noncomputable def c4387M : Machine 4 := unpackMachine4 809508477
noncomputable def c4387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c4cf1f3c7c0c00c3c303033c31
noncomputable def c4387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cfbf3e33cfc3ef33703230f833e
noncomputable def c4387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4387tl c4387tr
noncomputable def c4387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4387t⟩
theorem c4387tl_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387tl.values = true := by
  decide +kernel
theorem c4387tr_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387tr.values = true := by
  decide +kernel
theorem c4387t_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4387tl c4387tr (by decide +kernel) c4387tl_closed c4387tr_closed
noncomputable def c4387 : VerifiedNonhalting4 := ⟨c4387M,
  GhostNGram.check_neverHalts c4387M c4387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4387t_closed)⟩
noncomputable def c4388M : Machine 4 := unpackMachine4 815908477
noncomputable def c4388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030300f1
noncomputable def c4388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c4388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4388tl c4388tr
noncomputable def c4388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4388t⟩
theorem c4388tl_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388tl.values = true := by
  decide +kernel
theorem c4388tr_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388tr.values = true := by
  decide +kernel
theorem c4388t_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4388tl c4388tr (by decide +kernel) c4388tl_closed c4388tr_closed
noncomputable def c4388 : VerifiedNonhalting4 := ⟨c4388M,
  GhostNGram.check_neverHalts c4388M c4388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4388t_closed)⟩
noncomputable def c4389M : Machine 4 := unpackMachine4 822308477
noncomputable def c4389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330f0c0330ff000c00f033c0c0c
noncomputable def c4389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf37f0df337c0d03c43f13034f0d
noncomputable def c4389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4389tll c4389tlr
noncomputable def c4389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0f333cf0feccf8f3ecff8c3e00fb03ec3cb0320ccb332cfc833e
noncomputable def c4389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4389tl c4389tr
noncomputable def c4389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4389t⟩
theorem c4389tll_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tll.values = true := by
  decide +kernel
theorem c4389tlr_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tlr.values = true := by
  decide +kernel
theorem c4389tl_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4389tll c4389tlr (by decide +kernel) c4389tll_closed c4389tlr_closed
theorem c4389tr_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tr.values = true := by
  decide +kernel
theorem c4389t_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4389tl c4389tr (by decide +kernel) c4389tl_closed c4389tr_closed
noncomputable def c4389 : VerifiedNonhalting4 := ⟨c4389M,
  GhostNGram.check_neverHalts c4389M c4389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4389t_closed)⟩
noncomputable def c4390M : Machine 4 := unpackMachine4 825508477
noncomputable def c4390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334f0dfc340cd03c4c0d00c0c0c3c33c0d
noncomputable def c4390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33cf80f333cc03e0ccb332c3c8c3e
noncomputable def c4390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4390tl c4390tr
noncomputable def c4390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4390t⟩
theorem c4390tl_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390tl.values = true := by
  decide +kernel
theorem c4390tr_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390tr.values = true := by
  decide +kernel
theorem c4390t_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4390tl c4390tr (by decide +kernel) c4390tl_closed c4390tr_closed
noncomputable def c4390 : VerifiedNonhalting4 := ⟨c4390M,
  GhostNGram.check_neverHalts c4390M c4390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4390t_closed)⟩
noncomputable def c4391M : Machine 4 := unpackMachine4 828708477
noncomputable def c4391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcdc0c8ccdf334fcd03c7c0d00c0c0c3c33f0d
noncomputable def c4391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fccf3e03f8cf3cfc8c3e03cb0f20fc833e
noncomputable def c4391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4391tl c4391tr
noncomputable def c4391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4391t⟩
theorem c4391tl_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tl.values = true := by
  decide +kernel
theorem c4391tr_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tr.values = true := by
  decide +kernel
theorem c4391t_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4391tl c4391tr (by decide +kernel) c4391tl_closed c4391tr_closed
noncomputable def c4391 : VerifiedNonhalting4 := ⟨c4391M,
  GhostNGram.check_neverHalts c4391M c4391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4391t_closed)⟩
noncomputable def c4392M : Machine 4 := unpackMachine4 3331116477
noncomputable def c4392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0370f133c7cf1f03303100c0c3030300f1
noncomputable def c4392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0fccccf33c3370320ccff33
noncomputable def c4392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4392tl c4392tr
noncomputable def c4392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4392t⟩
theorem c4392tl_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392tl.values = true := by
  decide +kernel
theorem c4392tr_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392tr.values = true := by
  decide +kernel
theorem c4392t_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4392tl c4392tr (by decide +kernel) c4392tl_closed c4392tr_closed
noncomputable def c4392 : VerifiedNonhalting4 := ⟨c4392M,
  GhostNGram.check_neverHalts c4392M c4392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4392t_closed)⟩
noncomputable def c4393M : Machine 4 := unpackMachine4 5891116477
noncomputable def c4393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4c0df034c3100c3c3030300f1
noncomputable def c4393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc03cc0f0c3ccf300cf03303cc00f
noncomputable def c4393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4393tl c4393tr
noncomputable def c4393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4393t⟩
theorem c4393tl_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393tl.values = true := by
  decide +kernel
theorem c4393tr_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393tr.values = true := by
  decide +kernel
theorem c4393t_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4393tl c4393tr (by decide +kernel) c4393tl_closed c4393tr_closed
noncomputable def c4393 : VerifiedNonhalting4 := ⟨c4393M,
  GhostNGram.check_neverHalts c4393M c4393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4393t_closed)⟩
noncomputable def c4394M : Machine 4 := unpackMachine4 8451116477
noncomputable def c4394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0fc0c80f333ccc0df034c0c00c000c03c4032
noncomputable def c4394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4394t⟩
theorem c4394t_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394t.values = true := by
  decide +kernel
noncomputable def c4394 : VerifiedNonhalting4 := ⟨c4394M,
  GhostNGram.check_neverHalts c4394M c4394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4394t_closed)⟩
noncomputable def c4395M : Machine 4 := unpackMachine4 9731116477
noncomputable def c4395tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc430313f030f00c0f030f30c3ccc0fc300ccc0f030000c030300f0c0300c
noncomputable def c4395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30dfcc34fc0dfc0343c0dff034000d0c03430f10f0c400f10f3c4f00d
noncomputable def c4395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c4395tll c4395tlr
noncomputable def c4395trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f2f33c8c332330cbcc32f0ccbfccd300c80ccd0c337f0cd0f337c032
noncomputable def c4395trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3c3c0f0c03cf00f3f03cfcf33cfccf0f300ccc30f30f3cc000f
noncomputable def c4395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c4395trl c4395trr
noncomputable def c4395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4395tl c4395tr
noncomputable def c4395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c4395t⟩
theorem c4395tll_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395tll.values = true := by
  decide +kernel
theorem c4395tlr_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395tlr.values = true := by
  decide +kernel
theorem c4395tl_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c4395tll c4395tlr (by decide +kernel) c4395tll_closed c4395tlr_closed
theorem c4395trl_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395trl.values = true := by
  decide +kernel
theorem c4395trr_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395trr.values = true := by
  decide +kernel
theorem c4395tr_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c4395trl c4395trr (by decide +kernel) c4395trl_closed c4395trr_closed
theorem c4395t_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4395tl c4395tr (by decide +kernel) c4395tl_closed c4395tr_closed
noncomputable def c4395 : VerifiedNonhalting4 := ⟨c4395M,
  GhostNGram.check_neverHalts c4395M c4395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4395t_closed)⟩
noncomputable def c4396M : Machine 4 := unpackMachine4 12291116477
noncomputable def c4396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d33340f130c4f31f037ff03033f3000c3c30f3c0f0c
noncomputable def c4396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3c00f33ccff3303f0f2cfcb0323f37fcdccc8033
noncomputable def c4396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4396tl c4396tr
noncomputable def c4396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4396t⟩
theorem c4396tl_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396tl.values = true := by
  decide +kernel
theorem c4396tr_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396tr.values = true := by
  decide +kernel
theorem c4396t_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4396tl c4396tr (by decide +kernel) c4396tl_closed c4396tr_closed
noncomputable def c4396 : VerifiedNonhalting4 := ⟨c4396M,
  GhostNGram.check_neverHalts c4396M c4396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4396t_closed)⟩
noncomputable def c4397M : Machine 4 := unpackMachine4 16131116477
noncomputable def c4397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c4cf1f3c7c0c00c3c303033c31
noncomputable def c4397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcf3f33703233ccc3f
noncomputable def c4397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4397tl c4397tr
noncomputable def c4397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4397t⟩
theorem c4397tl_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tl.values = true := by
  decide +kernel
theorem c4397tr_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tr.values = true := by
  decide +kernel
theorem c4397t_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4397tl c4397tr (by decide +kernel) c4397tl_closed c4397tr_closed
noncomputable def c4397 : VerifiedNonhalting4 := ⟨c4397M,
  GhostNGram.check_neverHalts c4397M c4397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4397t_closed)⟩
noncomputable def c4398M : Machine 4 := unpackMachine4 18691116477
noncomputable def c4398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030300f1
noncomputable def c4398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c4398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4398tl c4398tr
noncomputable def c4398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4398t⟩
theorem c4398tl_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398tl.values = true := by
  decide +kernel
theorem c4398tr_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398tr.values = true := by
  decide +kernel
theorem c4398t_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4398tl c4398tr (by decide +kernel) c4398tl_closed c4398tr_closed
noncomputable def c4398 : VerifiedNonhalting4 := ⟨c4398M,
  GhostNGram.check_neverHalts c4398M c4398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4398t_closed)⟩
noncomputable def c4399M : Machine 4 := unpackMachine4 22531116477
noncomputable def c4399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf037f0d0337f0c03c7c0c00c0c0c3c30cf1
noncomputable def c4399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cffcf33fcc333cccb0f233cfff3
noncomputable def c4399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4399tl c4399tr
noncomputable def c4399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4399t⟩
theorem c4399tl_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tl.values = true := by
  decide +kernel
theorem c4399tr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tr.values = true := by
  decide +kernel
theorem c4399t_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4399tl c4399tr (by decide +kernel) c4399tl_closed c4399tr_closed
noncomputable def c4399 : VerifiedNonhalting4 := ⟨c4399M,
  GhostNGram.check_neverHalts c4399M c4399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4399t_closed)⟩
noncomputable def c4400M : Machine 4 := unpackMachine4 25091156477
noncomputable def c4400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cfdf3f4ffdf0c40f100c3c303033c3d
noncomputable def c4400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33cfcf30fcccff
noncomputable def c4400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4400tl c4400tr
noncomputable def c4400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4400t⟩
theorem c4400tl_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tl.values = true := by
  decide +kernel
theorem c4400tr_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tr.values = true := by
  decide +kernel
theorem c4400t_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4400tl c4400tr (by decide +kernel) c4400tl_closed c4400tr_closed
noncomputable def c4400 : VerifiedNonhalting4 := ⟨c4400M,
  GhostNGram.check_neverHalts c4400M c4400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4400t_closed)⟩
noncomputable def c4401M : Machine 4 := unpackMachine4 790388477
noncomputable def c4401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f4f0c03c4c0c00c03300c33c3d
noncomputable def c4401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3ce3f38cf30fcb3f2ccc80f2c3c8cce
noncomputable def c4401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4401tl c4401tr
noncomputable def c4401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4401t⟩
theorem c4401tl_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tl.values = true := by
  decide +kernel
theorem c4401tr_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tr.values = true := by
  decide +kernel
theorem c4401t_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4401tl c4401tr (by decide +kernel) c4401tl_closed c4401tr_closed
noncomputable def c4401 : VerifiedNonhalting4 := ⟨c4401M,
  GhostNGram.check_neverHalts c4401M c4401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4401t_closed)⟩
noncomputable def c4402M : Machine 4 := unpackMachine4 793588477
noncomputable def c4402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7f3df0f433d33f4f0c0cc4ff000c0cf030300f1
noncomputable def c4402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fccfce33383ce33cf0f20fcb332fff703203cb3f2
noncomputable def c4402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4402tl c4402tr
noncomputable def c4402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4402t⟩
theorem c4402tl_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402tl.values = true := by
  decide +kernel
theorem c4402tr_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402tr.values = true := by
  decide +kernel
theorem c4402t_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4402tl c4402tr (by decide +kernel) c4402tl_closed c4402tr_closed
noncomputable def c4402 : VerifiedNonhalting4 := ⟨c4402M,
  GhostNGram.check_neverHalts c4402M c4402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4402t_closed)⟩
noncomputable def c4403M : Machine 4 := unpackMachine4 796788477
noncomputable def c4403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd00c8f3dfcf7cfd03c4c3d00c0c0c3c33c3d
noncomputable def c4403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcccce3f380f3cfc830e0ccb332c3c80ce
noncomputable def c4403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4403tl c4403tr
noncomputable def c4403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4403t⟩
theorem c4403tl_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403tl.values = true := by
  decide +kernel
theorem c4403tr_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403tr.values = true := by
  decide +kernel
theorem c4403t_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4403tl c4403tr (by decide +kernel) c4403tl_closed c4403tr_closed
noncomputable def c4403 : VerifiedNonhalting4 := ⟨c4403M,
  GhostNGram.check_neverHalts c4403M c4403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4403t_closed)⟩
noncomputable def c4404M : Machine 4 := unpackMachine4 822388477
noncomputable def c4404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd3f300f10fc4c0c33303f000c0cf03fc03cc
noncomputable def c4404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcccfe0ffb3fec0f80fe3ff70320fcb0fe
noncomputable def c4404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4404tl c4404tr
noncomputable def c4404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4404t⟩
theorem c4404tl_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404tl.values = true := by
  decide +kernel
theorem c4404tr_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404tr.values = true := by
  decide +kernel
theorem c4404t_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4404tl c4404tr (by decide +kernel) c4404tl_closed c4404tr_closed
noncomputable def c4404 : VerifiedNonhalting4 := ⟨c4404M,
  GhostNGram.check_neverHalts c4404M c4404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4404t_closed)⟩
noncomputable def c4405M : Machine 4 := unpackMachine4 825588477
noncomputable def c4405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdffc7c3d0fc4cf1f3c4ff1ff33ccc3f33c0c00c0c0c33300f1
noncomputable def c4405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf33ff83fecffbffe33fb03ec3fb0323ff7ffd0fcbcfe
noncomputable def c4405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4405tl c4405tr
noncomputable def c4405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4405t⟩
theorem c4405tl_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tl.values = true := by
  decide +kernel
theorem c4405tr_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tr.values = true := by
  decide +kernel
theorem c4405t_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4405tl c4405tr (by decide +kernel) c4405tl_closed c4405tr_closed
noncomputable def c4405 : VerifiedNonhalting4 := ⟨c4405M,
  GhostNGram.check_neverHalts c4405M c4405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4405t_closed)⟩
noncomputable def c4406M : Machine 4 := unpackMachine4 828788477
noncomputable def c4406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f30fc8cfe0ff8cfd3ff40f100c0c0cf0f7032
noncomputable def c4406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4406t⟩
theorem c4406t_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406t.values = true := by
  decide +kernel
noncomputable def c4406 : VerifiedNonhalting4 := ⟨c4406M,
  GhostNGram.check_neverHalts c4406M c4406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4406t_closed)⟩
noncomputable def c4407M : Machine 4 := unpackMachine4 5891196477
noncomputable def c4407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f1f0f4c3100c3c3030300f1
noncomputable def c4407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cccf0f3f00f00cccf3003c0cf
noncomputable def c4407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4407tl c4407tr
noncomputable def c4407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4407t⟩
theorem c4407tl_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tl.values = true := by
  decide +kernel
theorem c4407tr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tr.values = true := by
  decide +kernel
theorem c4407t_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4407tl c4407tr (by decide +kernel) c4407tl_closed c4407tr_closed
noncomputable def c4407 : VerifiedNonhalting4 := ⟨c4407M,
  GhostNGram.check_neverHalts c4407M c4407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4407t_closed)⟩
noncomputable def c4408M : Machine 4 := unpackMachine4 8451196477
noncomputable def c4408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f4f0c03c4c0c00c03300c33c3d
noncomputable def c4408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccf0fcb3f2ccc80f2c3c8cf3
noncomputable def c4408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4408tl c4408tr
noncomputable def c4408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4408t⟩
theorem c4408tl_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tl.values = true := by
  decide +kernel
theorem c4408tr_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tr.values = true := by
  decide +kernel
theorem c4408t_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4408tl c4408tr (by decide +kernel) c4408tl_closed c4408tr_closed
noncomputable def c4408 : VerifiedNonhalting4 := ⟨c4408M,
  GhostNGram.check_neverHalts c4408M c4408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4408t_closed)⟩
noncomputable def c4409M : Machine 4 := unpackMachine4 18691196477
noncomputable def c4409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f7c3100c3c3030300f1
noncomputable def c4409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33cfcf3f0ffcff
noncomputable def c4409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4409tl c4409tr
noncomputable def c4409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4409t⟩
theorem c4409tl_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409tl.values = true := by
  decide +kernel
theorem c4409tr_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409tr.values = true := by
  decide +kernel
theorem c4409t_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4409tl c4409tr (by decide +kernel) c4409tl_closed c4409tr_closed
noncomputable def c4409 : VerifiedNonhalting4 := ⟨c4409M,
  GhostNGram.check_neverHalts c4409M c4409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4409t_closed)⟩
noncomputable def c4410M : Machine 4 := unpackMachine4 841596477
noncomputable def c4410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030300f1
noncomputable def c4410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3f038ccef33bcf3
noncomputable def c4410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4410tl c4410tr
noncomputable def c4410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4410t⟩
theorem c4410tl_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410tl.values = true := by
  decide +kernel
theorem c4410tr_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410tr.values = true := by
  decide +kernel
theorem c4410t_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4410tl c4410tr (by decide +kernel) c4410tl_closed c4410tr_closed
noncomputable def c4410 : VerifiedNonhalting4 := ⟨c4410M,
  GhostNGram.check_neverHalts c4410M c4410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4410t_closed)⟩
noncomputable def c4411M : Machine 4 := unpackMachine4 22607844477
noncomputable def c4411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f3300f100c0c0c33330f1
noncomputable def c4411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff33cfcf303fc03330cb00ef03b033
noncomputable def c4411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4411tl c4411tr
noncomputable def c4411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4411t⟩
theorem c4411tl_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411tl.values = true := by
  decide +kernel
theorem c4411tr_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411tr.values = true := by
  decide +kernel
theorem c4411t_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4411tl c4411tr (by decide +kernel) c4411tl_closed c4411tr_closed
noncomputable def c4411 : VerifiedNonhalting4 := ⟨c4411M,
  GhostNGram.check_neverHalts c4411M c4411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4411t_closed)⟩
noncomputable def c4412M : Machine 4 := unpackMachine4 857508477
noncomputable def c4412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3340320034c0d3c34f0c00c4f3000c0c3030300f1
noncomputable def c4412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fc3bcce03ccc0ef03b0f20ccb3320038f0e
noncomputable def c4412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4412tl c4412tr
noncomputable def c4412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4412t⟩
theorem c4412tl_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tl.values = true := by
  decide +kernel
theorem c4412tr_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tr.values = true := by
  decide +kernel
theorem c4412t_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4412tl c4412tr (by decide +kernel) c4412tl_closed c4412tr_closed
noncomputable def c4412 : VerifiedNonhalting4 := ⟨c4412M,
  GhostNGram.check_neverHalts c4412M c4412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4412t_closed)⟩
noncomputable def c4413M : Machine 4 := unpackMachine4 857588477
noncomputable def c4413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032ccc8f3d30f433d0ff4f0c0cc4ff000c0cf030300f1
noncomputable def c4413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcffcef338fce33cff0e033b3f2c3c83f2f038cce
noncomputable def c4413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4413tl c4413tr
noncomputable def c4413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4413t⟩
theorem c4413tl_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tl.values = true := by
  decide +kernel
theorem c4413tr_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tr.values = true := by
  decide +kernel
theorem c4413t_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4413tl c4413tr (by decide +kernel) c4413tl_closed c4413tr_closed
noncomputable def c4413 : VerifiedNonhalting4 := ⟨c4413M,
  GhostNGram.check_neverHalts c4413M c4413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4413t_closed)⟩
noncomputable def c4414M : Machine 4 := unpackMachine4 860644477
noncomputable def c4414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc0ef0380f300cb03200c0c0c03c400e
noncomputable def c4414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4414t⟩
theorem c4414t_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414t.values = true := by
  decide +kernel
noncomputable def c4414 : VerifiedNonhalting4 := ⟨c4414M,
  GhostNGram.check_neverHalts c4414M c4414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4414t_closed)⟩
noncomputable def c4415M : Machine 4 := unpackMachine4 8543844477
noncomputable def c4415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0380f333cc032c0c8c0c00c000c03c4c0e
noncomputable def c4415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4415t⟩
theorem c4415t_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415t.values = true := by
  decide +kernel
noncomputable def c4415 : VerifiedNonhalting4 := ⟨c4415M,
  GhostNGram.check_neverHalts c4415M c4415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4415t_closed)⟩
noncomputable def c4416M : Machine 4 := unpackMachine4 21343844477
noncomputable def c4416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf23fcbc32c0c8c3233c80f10f30fcc03300300fc0c0c33303f1
noncomputable def c4416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f3ccccf303fcc33cf38033c33b00ef0380ce0f38333
noncomputable def c4416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4416tl c4416tr
noncomputable def c4416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4416t⟩
theorem c4416tl_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tl.values = true := by
  decide +kernel
theorem c4416tr_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tr.values = true := by
  decide +kernel
theorem c4416t_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4416tl c4416tr (by decide +kernel) c4416tl_closed c4416tr_closed
noncomputable def c4416 : VerifiedNonhalting4 := ⟨c4416M,
  GhostNGram.check_neverHalts c4416M c4416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4416t_closed)⟩
noncomputable def c4417M : Machine 4 := unpackMachine4 870308477
noncomputable def c4417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334fff00c03000f10cfc0f3f0000c3f0303c3c03ff0
noncomputable def c4417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc0f3e0fcf830f303cc8f03e03f343fcd300c8333e
noncomputable def c4417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c4417tl c4417tr
noncomputable def c4417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c4417t⟩
theorem c4417tl_closed : every (GhostNGram.checkLocal c4417M c4417S 2) c4417tl.values = true := by
  decide +kernel
theorem c4417tr_closed : every (GhostNGram.checkLocal c4417M c4417S 2) c4417tr.values = true := by
  decide +kernel
theorem c4417t_closed : every (GhostNGram.checkLocal c4417M c4417S 2) c4417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c4417tl c4417tr (by decide +kernel) c4417tl_closed c4417tr_closed
noncomputable def c4417 : VerifiedNonhalting4 := ⟨c4417M,
  GhostNGram.check_neverHalts c4417M c4417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4417t_closed)⟩
noncomputable def c4418M : Machine 4 := unpackMachine4 873508477
noncomputable def c4418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c0c00c3c303033c31
noncomputable def c4418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3e33cc33ef337032f0f8f3e
noncomputable def c4418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4418tl c4418tr
noncomputable def c4418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4418t⟩
theorem c4418tl_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tl.values = true := by
  decide +kernel
theorem c4418tr_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tr.values = true := by
  decide +kernel
theorem c4418t_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4418tl c4418tr (by decide +kernel) c4418tl_closed c4418tr_closed
noncomputable def c4418 : VerifiedNonhalting4 := ⟨c4418M,
  GhostNGram.check_neverHalts c4418M c4418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4418t_closed)⟩
noncomputable def c4419M : Machine 4 := unpackMachine4 873588477
noncomputable def c4419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ffbc3e0ffbffef3f40f133f4c0c00c3c30f0c7032
noncomputable def c4419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4419t⟩
theorem c4419t_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419t.values = true := by
  decide +kernel
noncomputable def c4419 : VerifiedNonhalting4 := ⟨c4419M,
  GhostNGram.check_neverHalts c4419M c4419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4419t_closed)⟩
noncomputable def c4420M : Machine 4 := unpackMachine4 8556644477
noncomputable def c4420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb032f0c80f23c33f0c00c0c0c0c300f1
noncomputable def c4420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333fcf333fbcfe33cc3f3
noncomputable def c4420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4420tl c4420tr
noncomputable def c4420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4420t⟩
theorem c4420tl_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tl.values = true := by
  decide +kernel
theorem c4420tr_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tr.values = true := by
  decide +kernel
theorem c4420t_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4420tl c4420tr (by decide +kernel) c4420tl_closed c4420tr_closed
noncomputable def c4420 : VerifiedNonhalting4 := ⟨c4420M,
  GhostNGram.check_neverHalts c4420M c4420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4420t_closed)⟩
noncomputable def c4421M : Machine 4 := unpackMachine4 21356644477
noncomputable def c4421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ff300f1c3c73cc00c0c0c0f30fcc
noncomputable def c4421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ff0fe30fbc3e03f8cf3
noncomputable def c4421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4421tl c4421tr
noncomputable def c4421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4421t⟩
theorem c4421tl_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tl.values = true := by
  decide +kernel
theorem c4421tr_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tr.values = true := by
  decide +kernel
theorem c4421t_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4421tl c4421tr (by decide +kernel) c4421tl_closed c4421tr_closed
noncomputable def c4421 : VerifiedNonhalting4 := ⟨c4421M,
  GhostNGram.check_neverHalts c4421M c4421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4421t_closed)⟩
noncomputable def c4422M : Machine 4 := unpackMachine4 8559844477
noncomputable def c4422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80f1c0cbc320c30f0c00c0c0cf033f0c
noncomputable def c4422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcfc0f33cfcf333fbcfef0cc3f3
noncomputable def c4422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4422tl c4422tr
noncomputable def c4422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4422t⟩
theorem c4422tl_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tl.values = true := by
  decide +kernel
theorem c4422tr_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tr.values = true := by
  decide +kernel
theorem c4422t_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4422tl c4422tr (by decide +kernel) c4422tl_closed c4422tr_closed
noncomputable def c4422 : VerifiedNonhalting4 := ⟨c4422M,
  GhostNGram.check_neverHalts c4422M c4422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4422t_closed)⟩
noncomputable def c4423M : Machine 4 := unpackMachine4 21359844477
noncomputable def c4423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c0c8fccff300f1c3303cc00c0c0c03333cc
noncomputable def c4423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3ccc3fc3f8c3300fbc3e03fbc33
noncomputable def c4423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4423tl c4423tr
noncomputable def c4423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4423t⟩
theorem c4423tl_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423tl.values = true := by
  decide +kernel
theorem c4423tr_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423tr.values = true := by
  decide +kernel
theorem c4423t_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4423tl c4423tr (by decide +kernel) c4423tl_closed c4423tr_closed
noncomputable def c4423 : VerifiedNonhalting4 := ⟨c4423M,
  GhostNGram.check_neverHalts c4423M c4423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4423t_closed)⟩
noncomputable def c4424M : Machine 4 := unpackMachine4 886308477
noncomputable def c4424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c8332ccc83cd03c43f1c0c8ccc3c300cc3fc003003c0cf03030fcc
noncomputable def c4424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff303cccf3cffb0fef3fbffe3cf833eccf8c3e00fb03ef0fbf3e
noncomputable def c4424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4424tl c4424tr
noncomputable def c4424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4424t⟩
theorem c4424tl_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tl.values = true := by
  decide +kernel
theorem c4424tr_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tr.values = true := by
  decide +kernel
theorem c4424t_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4424tl c4424tr (by decide +kernel) c4424tl_closed c4424tr_closed
noncomputable def c4424 : VerifiedNonhalting4 := ⟨c4424M,
  GhostNGram.check_neverHalts c4424M c4424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4424t_closed)⟩
noncomputable def c4425M : Machine 4 := unpackMachine4 886388477
noncomputable def c4425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcc3fecff8ffe03fb0fe0fcb03ef0f8cfe
noncomputable def c4425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4425tl c4425tr
noncomputable def c4425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4425t⟩
theorem c4425tl_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tl.values = true := by
  decide +kernel
theorem c4425tr_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tr.values = true := by
  decide +kernel
theorem c4425t_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4425tl c4425tr (by decide +kernel) c4425tl_closed c4425tr_closed
noncomputable def c4425 : VerifiedNonhalting4 := ⟨c4425M,
  GhostNGram.check_neverHalts c4425M c4425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4425t_closed)⟩
noncomputable def c4426M : Machine 4 := unpackMachine4 886396477
noncomputable def c4426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3fe3ff8cf3c3f8cfec0fbc3e03f83fe
noncomputable def c4426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4426tl c4426tr
noncomputable def c4426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4426t⟩
theorem c4426tl_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tl.values = true := by
  decide +kernel
theorem c4426tr_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tr.values = true := by
  decide +kernel
theorem c4426t_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4426tl c4426tr (by decide +kernel) c4426tl_closed c4426tr_closed
noncomputable def c4426 : VerifiedNonhalting4 := ⟨c4426M,
  GhostNGram.check_neverHalts c4426M c4426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4426t_closed)⟩
noncomputable def c4427M : Machine 4 := unpackMachine4 889508477
noncomputable def c4427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8fcdc0c80f100c0c0c3c30ccd
noncomputable def c4427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3ecfcbc3e0cfbcfe
noncomputable def c4427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4427tl c4427tr
noncomputable def c4427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4427t⟩
theorem c4427tl_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427tl.values = true := by
  decide +kernel
theorem c4427tr_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427tr.values = true := by
  decide +kernel
theorem c4427t_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4427tl c4427tr (by decide +kernel) c4427tl_closed c4427tr_closed
noncomputable def c4427 : VerifiedNonhalting4 := ⟨c4427M,
  GhostNGram.check_neverHalts c4427M c4427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4427t_closed)⟩
noncomputable def c4428M : Machine 4 := unpackMachine4 889588477
noncomputable def c4428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdffc4cfd0fc4cf1f3c4ff1ff33ccc3f33c0c00c0c0c33300f1
noncomputable def c4428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf33ff83fecffbffec3fb03ef0fb0323ff7ffd0fc8cfe
noncomputable def c4428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4428tl c4428tr
noncomputable def c4428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4428t⟩
theorem c4428tl_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tl.values = true := by
  decide +kernel
theorem c4428tr_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tr.values = true := by
  decide +kernel
theorem c4428t_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4428tl c4428tr (by decide +kernel) c4428tl_closed c4428tr_closed
noncomputable def c4428 : VerifiedNonhalting4 := ⟨c4428M,
  GhostNGram.check_neverHalts c4428M c4428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4428t_closed)⟩
noncomputable def c4429M : Machine 4 := unpackMachine4 892644477
noncomputable def c4429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcccfe0ff8ffec0c83f200c0c0c03c7c3e
noncomputable def c4429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4429t⟩
theorem c4429t_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429t.values = true := by
  decide +kernel
noncomputable def c4429 : VerifiedNonhalting4 := ⟨c4429M,
  GhostNGram.check_neverHalts c4429M c4429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4429t_closed)⟩
noncomputable def c4430M : Machine 4 := unpackMachine4 8575844477
noncomputable def c4430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc80f2c3c8f0c03c4c0c00c03300c33032
noncomputable def c4430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccf3ffbffefcf8cfef3f8cf3
noncomputable def c4430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4430tl c4430tr
noncomputable def c4430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4430t⟩
theorem c4430tl_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430tl.values = true := by
  decide +kernel
theorem c4430tr_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430tr.values = true := by
  decide +kernel
theorem c4430t_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4430tl c4430tr (by decide +kernel) c4430tl_closed c4430tr_closed
noncomputable def c4430 : VerifiedNonhalting4 := ⟨c4430M,
  GhostNGram.check_neverHalts c4430M c4430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4430t_closed)⟩
noncomputable def c4431M : Machine 4 := unpackMachine4 21375844477
noncomputable def c4431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc7032c0f83cc3f30c0c00c03f033300f1
noncomputable def c4431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fccff333fcffefff83fe33fbcfecff8cf3
noncomputable def c4431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4431tl c4431tr
noncomputable def c4431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4431t⟩
theorem c4431tl_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tl.values = true := by
  decide +kernel
theorem c4431tr_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tr.values = true := by
  decide +kernel
theorem c4431t_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4431tl c4431tr (by decide +kernel) c4431tl_closed c4431tr_closed
noncomputable def c4431 : VerifiedNonhalting4 := ⟨c4431M,
  GhostNGram.check_neverHalts c4431M c4431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4431t_closed)⟩
noncomputable def c4432M : Machine 4 := unpackMachine4 3459092477
noncomputable def c4432tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6c14acd0015b052b3400004336714001aa52b340056a94acd0000a0001030002ab3640c00000000601b4280001800000acd86000002b36714
noncomputable def c4432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x368a529594002a959b3500010566cd40028e19b3500019b0ca04ada0003815015a01c3340ada00002810000000ca040002959b35
noncomputable def c4432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759554768) c4432tll c4432tlr
noncomputable def c4432trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d056676805429599da001ca56676805441599da2b6838295940da007056503690529594ada414a565036838295940540000382
noncomputable def c4432trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a386693c056a959a4f001b056693c056c159a4f0000accdaec00043336bb015a000287c00280076a3000aaccda8c006a959a4f
noncomputable def c4432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1893833178) c4432trl c4432trr
noncomputable def c4432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745756992869) c4432tl c4432tr
noncomputable def c4432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70cc15952b2acd80380e0a8294a5280018000), (unpackWindows 5 3 5 0x15b4015a00340028000), c4432t⟩
theorem c4432tll_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432tll.values = true := by
  decide +kernel
theorem c4432tlr_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432tlr.values = true := by
  decide +kernel
theorem c4432tl_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759554768) c4432tll c4432tlr (by decide +kernel) c4432tll_closed c4432tlr_closed
theorem c4432trl_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432trl.values = true := by
  decide +kernel
theorem c4432trr_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432trr.values = true := by
  decide +kernel
theorem c4432tr_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1893833178) c4432trl c4432trr (by decide +kernel) c4432trl_closed c4432trr_closed
theorem c4432t_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745756992869) c4432tl c4432tr (by decide +kernel) c4432tl_closed c4432tr_closed
noncomputable def c4432 : VerifiedNonhalting4 := ⟨c4432M,
  GhostNGram.check_neverHalts c4432M c4432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4432t_closed)⟩
noncomputable def c4433M : Machine 4 := unpackMachine4 3459108477
noncomputable def c4433tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x138a8e6e9d84e2ae9ba76138ace739b84e2a39ce6e138aba739b84e2a01ba76138a80739b84e2a374e6e0002800050c00000000601b8280001804e2a000e6e138acdd39b8
noncomputable def c4433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x27039bab6409c3a6ead90270e9cdd5409c4e73755027001bab6409c0dd37550271374dd54adc00037152b700000a040000003281027001cdd5409c0e73755
noncomputable def c4433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342930610648) c4433tll c4433tlr
noncomputable def c4433trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x48e6eee20012e9bbb880003ad6ec20021375add40550000382015a01bbb8800d3a6eb75003539badd405d006eb750270375ab6409c4dd6ad9003439badd40080dd6b75
noncomputable def c4433trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13375b1dc004bad6c77000a001daac0028dddd370012375b1dc0003add817015a000307c0003add483000a375bba80004dd6eea00016b7520c0004dddd27
noncomputable def c4433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290202850) c4433trl c4433trr
noncomputable def c4433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41958173401) c4433tl c4433tr
noncomputable def c4433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xeb5a6eb0dd69ce6e9cc739cdd31ba601ce7373a6e1cdc01b80018000), (unpackWindows 6 3 5 0xadc0138015a00240028000), c4433t⟩
theorem c4433tll_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433tll.values = true := by
  decide +kernel
theorem c4433tlr_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433tlr.values = true := by
  decide +kernel
theorem c4433tl_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342930610648) c4433tll c4433tlr (by decide +kernel) c4433tll_closed c4433tlr_closed
theorem c4433trl_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433trl.values = true := by
  decide +kernel
theorem c4433trr_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433trr.values = true := by
  decide +kernel
theorem c4433tr_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290202850) c4433trl c4433trr (by decide +kernel) c4433trl_closed c4433trr_closed
theorem c4433t_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41958173401) c4433tl c4433tr (by decide +kernel) c4433tl_closed c4433tr_closed
noncomputable def c4433 : VerifiedNonhalting4 := ⟨c4433M,
  GhostNGram.check_neverHalts c4433M c4433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4433t_closed)⟩
noncomputable def c4434M : Machine 4 := unpackMachine4 3459116477
noncomputable def c4434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3c40cdc0c403030c0c0c03c7032
noncomputable def c4434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4434t⟩
theorem c4434t_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434t.values = true := by
  decide +kernel
noncomputable def c4434 : VerifiedNonhalting4 := ⟨c4434M,
  GhostNGram.check_neverHalts c4434M c4434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4434t_closed)⟩
noncomputable def c4435M : Machine 4 := unpackMachine4 3459188477
noncomputable def c4435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf2cff70fd0ff7032c0f40f1c3c4c0c00c0c30c0c40fd
noncomputable def c4435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fc0f333c3cf3fcc3f3cfcccf33fcbff2f3cfff3
noncomputable def c4435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4435tl c4435tr
noncomputable def c4435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4435t⟩
theorem c4435tl_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tl.values = true := by
  decide +kernel
theorem c4435tr_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tr.values = true := by
  decide +kernel
theorem c4435t_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4435tl c4435tr (by decide +kernel) c4435tl_closed c4435tr_closed
noncomputable def c4435 : VerifiedNonhalting4 := ⟨c4435M,
  GhostNGram.check_neverHalts c4435M c4435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4435t_closed)⟩
noncomputable def c4436M : Machine 4 := unpackMachine4 3459196477
noncomputable def c4436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030300f1
noncomputable def c4436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c4436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4436tl c4436tr
noncomputable def c4436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4436t⟩
theorem c4436tl_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tl.values = true := by
  decide +kernel
theorem c4436tr_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tr.values = true := by
  decide +kernel
theorem c4436t_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4436tl c4436tr (by decide +kernel) c4436tl_closed c4436tr_closed
noncomputable def c4436 : VerifiedNonhalting4 := ⟨c4436M,
  GhostNGram.check_neverHalts c4436M c4436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4436t_closed)⟩
noncomputable def c4437M : Machine 4 := unpackMachine4 9859092477
noncomputable def c4437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc0c80f333cc00d3034c0c00c000c03c4032
noncomputable def c4437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4437t⟩
theorem c4437t_closed : every (GhostNGram.checkLocal c4437M c4437S 1) c4437t.values = true := by
  decide +kernel
noncomputable def c4437 : VerifiedNonhalting4 := ⟨c4437M,
  GhostNGram.check_neverHalts c4437M c4437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4437t_closed)⟩
noncomputable def c4438M : Machine 4 := unpackMachine4 11158244477
noncomputable def c4438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30380f333cc032c0c8c0c00c000c03c400e
noncomputable def c4438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4438t⟩
theorem c4438t_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438t.values = true := by
  decide +kernel
noncomputable def c4438 : VerifiedNonhalting4 := ⟨c4438M,
  GhostNGram.check_neverHalts c4438M c4438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4438t_closed)⟩
noncomputable def c4439M : Machine 4 := unpackMachine4 14979092477
noncomputable def c4439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0c03c4ccdf03030c00c3c303030f0c
noncomputable def c4439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffff3f0fccfff3cc3f303cb0f233ccff3
noncomputable def c4439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4439tl c4439tr
noncomputable def c4439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4439t⟩
theorem c4439tl_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439tl.values = true := by
  decide +kernel
theorem c4439tr_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439tr.values = true := by
  decide +kernel
theorem c4439t_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4439tl c4439tr (by decide +kernel) c4439tl_closed c4439tr_closed
noncomputable def c4439 : VerifiedNonhalting4 := ⟨c4439M,
  GhostNGram.check_neverHalts c4439M c4439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4439t_closed)⟩
noncomputable def c4440M : Machine 4 := unpackMachine4 16259092477
noncomputable def c4440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337f0cf0c40f1f03030c00c3c303030f0c
noncomputable def c4440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcff3ffcfc3f33cfcf3c0c80f2c3c83f3
noncomputable def c4440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4440tl c4440tr
noncomputable def c4440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4440t⟩
theorem c4440tl_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440tl.values = true := by
  decide +kernel
theorem c4440tr_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440tr.values = true := by
  decide +kernel
theorem c4440t_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4440tl c4440tr (by decide +kernel) c4440tl_closed c4440tr_closed
noncomputable def c4440 : VerifiedNonhalting4 := ⟨c4440M,
  GhostNGram.check_neverHalts c4440M c4440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4440t_closed)⟩
noncomputable def c4441M : Machine 4 := unpackMachine4 16259116477
noncomputable def c4441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c0c00c3c303033c31
noncomputable def c4441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcf3f33703233cfc3f
noncomputable def c4441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4441tl c4441tr
noncomputable def c4441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4441t⟩
theorem c4441tl_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tl.values = true := by
  decide +kernel
theorem c4441tr_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tr.values = true := by
  decide +kernel
theorem c4441t_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4441tl c4441tr (by decide +kernel) c4441tl_closed c4441tr_closed
noncomputable def c4441 : VerifiedNonhalting4 := ⟨c4441M,
  GhostNGram.check_neverHalts c4441M c4441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4441t_closed)⟩
noncomputable def c4442M : Machine 4 := unpackMachine4 16259196477
noncomputable def c4442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf3f3cc3fff3f40f133f4c0c00c3c30f0c7032
noncomputable def c4442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4442t⟩
theorem c4442t_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442t.values = true := by
  decide +kernel
noncomputable def c4442 : VerifiedNonhalting4 := ⟨c4442M,
  GhostNGram.check_neverHalts c4442M c4442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4442t_closed)⟩
noncomputable def c4443M : Machine 4 := unpackMachine4 21404644477
noncomputable def c4443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f320fc703230c8ccc3f30c0c00c03f03c300f1
noncomputable def c4443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fff3f03ff3ce33cf30ecfcb00ec338ff3
noncomputable def c4443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4443tl c4443tr
noncomputable def c4443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4443t⟩
theorem c4443tl_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443tl.values = true := by
  decide +kernel
theorem c4443tr_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443tr.values = true := by
  decide +kernel
theorem c4443t_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4443tl c4443tr (by decide +kernel) c4443tl_closed c4443tr_closed
noncomputable def c4443 : VerifiedNonhalting4 := ⟨c4443M,
  GhostNGram.check_neverHalts c4443M c4443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4443t_closed)⟩
noncomputable def c4444M : Machine 4 := unpackMachine4 21436644477
noncomputable def c4444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccf3f0ff0fe3fcb03ecffb03203c43f133300300fc0c0c3f30cf2
noncomputable def c4444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4444t⟩
theorem c4444t_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444t.values = true := by
  decide +kernel
noncomputable def c4444 : VerifiedNonhalting4 := ⟨c4444M,
  GhostNGram.check_neverHalts c4444M c4444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4444t_closed)⟩
noncomputable def c4445M : Machine 4 := unpackMachine4 22659092477
noncomputable def c4445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc80f20f34fcdc0c8f0c03c4c0c00c03300c30ccd
noncomputable def c4445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0fccff30fcb3f233cfc3f
noncomputable def c4445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4445tl c4445tr
noncomputable def c4445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4445t⟩
theorem c4445tl_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445tl.values = true := by
  decide +kernel
theorem c4445tr_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445tr.values = true := by
  decide +kernel
theorem c4445t_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4445tl c4445tr (by decide +kernel) c4445tl_closed c4445tr_closed
noncomputable def c4445 : VerifiedNonhalting4 := ⟨c4445M,
  GhostNGram.check_neverHalts c4445M c4445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4445t_closed)⟩
noncomputable def c4446M : Machine 4 := unpackMachine4 22659116477
noncomputable def c4446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8fcdc0c80f100c0c0c3c30ccd
noncomputable def c4446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fcfc8cf33fcc33f
noncomputable def c4446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4446tl c4446tr
noncomputable def c4446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4446t⟩
theorem c4446tl_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tl.values = true := by
  decide +kernel
theorem c4446tr_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tr.values = true := by
  decide +kernel
theorem c4446t_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4446tl c4446tr (by decide +kernel) c4446tl_closed c4446tr_closed
noncomputable def c4446 : VerifiedNonhalting4 := ⟨c4446M,
  GhostNGram.check_neverHalts c4446M c4446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4446t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4447M : Machine 4 := unpackMachine4 23958244477
noncomputable def c4447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc80f2c3c8f0c03c4c0c00c03300c33032
noncomputable def c4447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0fccff30f38fce33cfc3f
noncomputable def c4447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4447tl c4447tr
noncomputable def c4447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4447t⟩
theorem c4447tl_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tl.values = true := by
  decide +kernel
theorem c4447tr_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tr.values = true := by
  decide +kernel
theorem c4447t_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4447tl c4447tr (by decide +kernel) c4447tl_closed c4447tr_closed
noncomputable def c4447 : VerifiedNonhalting4 := ⟨c4447M,
  GhostNGram.check_neverHalts c4447M c4447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4447t_closed)⟩
noncomputable def c4448M : Machine 4 := unpackMachine4 1030244477
noncomputable def c4448tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc00033000c0c030c3f0000c003f0c0fc3c3f0
noncomputable def c4448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7f3cc003c733cc30f33c3cc0cf30f3cc
noncomputable def c4448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c4448tll c4448tlr
noncomputable def c4448trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8fff1fffc43ff1c3fc4cff1f3fc73ff1
noncomputable def c4448trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cf00f30c3cfc0ce0033b00ce3033800f3
noncomputable def c4448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4448trl c4448trr
noncomputable def c4448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4448tl c4448tr
noncomputable def c4448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4448t⟩
theorem c4448tll_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448tll.values = true := by
  decide +kernel
theorem c4448tlr_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448tlr.values = true := by
  decide +kernel
theorem c4448tl_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c4448tll c4448tlr (by decide +kernel) c4448tll_closed c4448tlr_closed
theorem c4448trl_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448trl.values = true := by
  decide +kernel
theorem c4448trr_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448trr.values = true := by
  decide +kernel
theorem c4448tr_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4448trl c4448trr (by decide +kernel) c4448trl_closed c4448trr_closed
theorem c4448t_closed : every (GhostNGram.checkLocal c4448M c4448S 2) c4448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4448tl c4448tr (by decide +kernel) c4448tl_closed c4448tr_closed
noncomputable def c4448 : VerifiedNonhalting4 := ⟨c4448M,
  GhostNGram.check_neverHalts c4448M c4448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4448t_closed)⟩
noncomputable def c4449M : Machine 4 := unpackMachine4 1033508477
noncomputable def c4449t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f33033800f3300cb000d000c800ce03fc433cc003c4300c000c003f000f30000d
noncomputable def c4449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4449t⟩
theorem c4449t_closed : every (GhostNGram.checkLocal c4449M c4449S 2) c4449t.values = true := by
  decide +kernel
noncomputable def c4449 : VerifiedNonhalting4 := ⟨c4449M,
  GhostNGram.check_neverHalts c4449M c4449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4449t_closed)⟩
noncomputable def c4450M : Machine 4 := unpackMachine4 1033516477
noncomputable def c4450tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x500e5b6a800005db64950c00000000ef81400000db64f81400000db649180000050000050c00000000001802ab9500000180cab9500000180aab950000050c
noncomputable def c4450tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x155c002db6c001559002db534e5559002db53400000002db6c0e439500e5b534e555900e5b6a82ab9500e5b5340439500e5b53400005002db534
noncomputable def c4450tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23472011327144) c4450tlll c4450tllr
noncomputable def c4450tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6c9232815721cdb64f8548721cdb64f8540000000003281e555cdb64f8540155c000ef854e555c000ef8540155cdb64f8540021cdb64f854
noncomputable def c4450tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x155c000039550021c1cb6dac95721c1cb6dac98721c1cb6dac9e555c00003ac9000001cb6d9150021c00000b1d5721c00000b1d0155c1cb6dac9
noncomputable def c4450tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 95867521) c4450tlrl c4450tlrr
noncomputable def c4450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4034503302297280) c4450tll c4450tlr
noncomputable def c4450trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xaa00000382000aa05b6dcf1572aa05b6dcf1872aa05b6dcf1572aa1cb6d9650155c00000ad95655c00000ad9000aa1cb6d965872aa1cb6d965
noncomputable def c4450trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xe439096db2e3e2ab9096db2e3eaab9096db2e3e0439096db2e3eaab9000007e3e000aa96db2e260001000007e3e2ab9000007e3e0001096db2e3e
noncomputable def c4450trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1533449353560962) c4450trll c4450trlr
noncomputable def c4450trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x596db27ab00005000077ab2ab95000077abaab95000077abaab2a00016e6e872aa00072e6e000aa00016e6e2ab2a00016e6e0000096db2483
noncomputable def c4450trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xaab9000016df3aab2a00072df30001000016df32ab9000016df3000aa00072df3aab9596db27ab0439596db27abe439596db27ab2ab2a00072df3
noncomputable def c4450trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 751608922843051) c4450trrl c4450trrr
noncomputable def c4450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1533449354030702) c4450trl c4450trr
noncomputable def c4450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1518820694964565) c4450tl c4450tr
noncomputable def c4450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x2db00e5b0001696db2000721cb6ddb649000070000300000), (unpackWindows 24 4 5 0x8721c5721c0021c5655ce555c0155ce555901559e439504395aab952ab95e439004390aab902ab9000010aab2a2ab2a872aa572aa000aa0000500000), c4450t⟩
theorem c4450tlll_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tlll.values = true := by
  decide +kernel
theorem c4450tllr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tllr.values = true := by
  decide +kernel
theorem c4450tll_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23472011327144) c4450tlll c4450tllr (by decide +kernel) c4450tlll_closed c4450tllr_closed
theorem c4450tlrl_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tlrl.values = true := by
  decide +kernel
theorem c4450tlrr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tlrr.values = true := by
  decide +kernel
theorem c4450tlr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 95867521) c4450tlrl c4450tlrr (by decide +kernel) c4450tlrl_closed c4450tlrr_closed
theorem c4450tl_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4034503302297280) c4450tll c4450tlr (by decide +kernel) c4450tll_closed c4450tlr_closed
theorem c4450trll_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trll.values = true := by
  decide +kernel
theorem c4450trlr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trlr.values = true := by
  decide +kernel
theorem c4450trl_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1533449353560962) c4450trll c4450trlr (by decide +kernel) c4450trll_closed c4450trlr_closed
theorem c4450trrl_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trrl.values = true := by
  decide +kernel
theorem c4450trrr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trrr.values = true := by
  decide +kernel
theorem c4450trr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 751608922843051) c4450trrl c4450trrr (by decide +kernel) c4450trrl_closed c4450trrr_closed
theorem c4450tr_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1533449354030702) c4450trl c4450trr (by decide +kernel) c4450trl_closed c4450trr_closed
theorem c4450t_closed : every (GhostNGram.checkLocal c4450M c4450S 3) c4450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1518820694964565) c4450tl c4450tr (by decide +kernel) c4450tl_closed c4450tr_closed
noncomputable def c4450 : VerifiedNonhalting4 := ⟨c4450M,
  GhostNGram.check_neverHalts c4450M c4450S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4450t_closed)⟩
noncomputable def c4451M : Machine 4 := unpackMachine4 1033588477
noncomputable def c4451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcc0ff3003cc000c00ff00c03033cc
noncomputable def c4451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff703fd03ff700fd000f7003d003f403fd
noncomputable def c4451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4451tll c4451tlr
noncomputable def c4451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30338cff200338c3f2003c8c0f200fc80ff2
noncomputable def c4451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc30f330f380fce33f3803f3
noncomputable def c4451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c4451trl c4451trr
noncomputable def c4451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4451tl c4451tr
noncomputable def c4451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4451t⟩
theorem c4451tll_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451tll.values = true := by
  decide +kernel
theorem c4451tlr_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451tlr.values = true := by
  decide +kernel
theorem c4451tl_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4451tll c4451tlr (by decide +kernel) c4451tll_closed c4451tlr_closed
theorem c4451trl_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451trl.values = true := by
  decide +kernel
theorem c4451trr_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451trr.values = true := by
  decide +kernel
theorem c4451tr_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c4451trl c4451trr (by decide +kernel) c4451trl_closed c4451trr_closed
theorem c4451t_closed : every (GhostNGram.checkLocal c4451M c4451S 2) c4451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4451tl c4451tr (by decide +kernel) c4451tl_closed c4451tr_closed
noncomputable def c4451 : VerifiedNonhalting4 := ⟨c4451M,
  GhostNGram.check_neverHalts c4451M c4451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4451t_closed)⟩
noncomputable def c4452M : Machine 4 := unpackMachine4 1033596477
noncomputable def c4452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f700fd03fc43fcc003c4003d00f303ff00c03033f0000c003f003fc033cc
noncomputable def c4452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff333fcc30f3003ccc0f330fccc0ce30f38c03203ff70ffd00338cfce
noncomputable def c4452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c4452tl c4452tr
noncomputable def c4452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4452t⟩
theorem c4452tl_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452tl.values = true := by
  decide +kernel
theorem c4452tr_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452tr.values = true := by
  decide +kernel
theorem c4452t_closed : every (GhostNGram.checkLocal c4452M c4452S 2) c4452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c4452tl c4452tr (by decide +kernel) c4452tl_closed c4452tr_closed
noncomputable def c4452 : VerifiedNonhalting4 := ⟨c4452M,
  GhostNGram.check_neverHalts c4452M c4452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4452t_closed)⟩
noncomputable def c4453M : Machine 4 := unpackMachine4 1036644477
noncomputable def c4453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cc0c03003ccc0f30c3f0000c003f0c0fc3c3f0
noncomputable def c4453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc700f103fc7f3cc0cf3333cc3cf3000f1
noncomputable def c4453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c4453tll c4453tlr
noncomputable def c4453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x380032300c8fff1f3fc43ff1cffc7fff1
noncomputable def c4453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cf00f30c3cfc0ce0033b00ce3033800f3
noncomputable def c4453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c4453trl c4453trr
noncomputable def c4453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c4453tl c4453tr
noncomputable def c4453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4453t⟩
theorem c4453tll_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453tll.values = true := by
  decide +kernel
theorem c4453tlr_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453tlr.values = true := by
  decide +kernel
theorem c4453tl_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c4453tll c4453tlr (by decide +kernel) c4453tll_closed c4453tlr_closed
theorem c4453trl_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453trl.values = true := by
  decide +kernel
theorem c4453trr_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453trr.values = true := by
  decide +kernel
theorem c4453tr_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c4453trl c4453trr (by decide +kernel) c4453trl_closed c4453trr_closed
theorem c4453t_closed : every (GhostNGram.checkLocal c4453M c4453S 2) c4453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c4453tl c4453tr (by decide +kernel) c4453tl_closed c4453tr_closed
noncomputable def c4453 : VerifiedNonhalting4 := ⟨c4453M,
  GhostNGram.check_neverHalts c4453M c4453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4453t_closed)⟩
noncomputable def c4454M : Machine 4 := unpackMachine4 2319844477
noncomputable def c4454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce33cc0f100c0c0c0f33032
noncomputable def c4454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4454t⟩
theorem c4454t_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454t.values = true := by
  decide +kernel
noncomputable def c4454 : VerifiedNonhalting4 := ⟨c4454M,
  GhostNGram.check_neverHalts c4454M c4454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4454t_closed)⟩
noncomputable def c4455M : Machine 4 := unpackMachine4 4879844477
noncomputable def c4455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cc0c03003ccc0f30c3f0000c003f0c0fc3c3f0
noncomputable def c4455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc700f103fc7f3cc0cf3333cc3cf3000f1
noncomputable def c4455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c4455tll c4455tlr
noncomputable def c4455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3380032300c8fff1f3fc43ff1cffc7fff1
noncomputable def c4455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003f30f30003f00f33033bc0ce003cc30f3
noncomputable def c4455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c4455trl c4455trr
noncomputable def c4455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c4455tl c4455tr
noncomputable def c4455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4455t⟩
theorem c4455tll_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455tll.values = true := by
  decide +kernel
theorem c4455tlr_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455tlr.values = true := by
  decide +kernel
theorem c4455tl_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c4455tll c4455tlr (by decide +kernel) c4455tll_closed c4455tlr_closed
theorem c4455trl_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455trl.values = true := by
  decide +kernel
theorem c4455trr_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455trr.values = true := by
  decide +kernel
theorem c4455tr_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c4455trl c4455trr (by decide +kernel) c4455trl_closed c4455trr_closed
theorem c4455t_closed : every (GhostNGram.checkLocal c4455M c4455S 2) c4455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c4455tl c4455tr (by decide +kernel) c4455tl_closed c4455tr_closed
noncomputable def c4455 : VerifiedNonhalting4 := ⟨c4455M,
  GhostNGram.check_neverHalts c4455M c4455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4455t_closed)⟩
noncomputable def c4456M : Machine 4 := unpackMachine4 6159844477
noncomputable def c4456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf3330f000c00f030303cc
noncomputable def c4456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3003f0ce00cccf3c0cb00ecfc4ff1ffc40ce
noncomputable def c4456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4456tl c4456tr
noncomputable def c4456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4456t⟩
theorem c4456tl_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tl.values = true := by
  decide +kernel
theorem c4456tr_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tr.values = true := by
  decide +kernel
theorem c4456t_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4456tl c4456tr (by decide +kernel) c4456tl_closed c4456tr_closed
noncomputable def c4456 : VerifiedNonhalting4 := ⟨c4456M,
  GhostNGram.check_neverHalts c4456M c4456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4456t_closed)⟩
noncomputable def c4457M : Machine 4 := unpackMachine4 8719844477
noncomputable def c4457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce33cc0f100c0c0c0f33032
noncomputable def c4457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4457t⟩
theorem c4457t_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457t.values = true := by
  decide +kernel
noncomputable def c4457 : VerifiedNonhalting4 := ⟨c4457M,
  GhostNGram.check_neverHalts c4457M c4457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4457t_closed)⟩
noncomputable def c4458M : Machine 4 := unpackMachine4 11279844477
noncomputable def c4458t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f0c3cc000f30338c0320033800f303fc433cc003c4300c000c003f000f300032
noncomputable def c4458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4458t⟩
theorem c4458t_closed : every (GhostNGram.checkLocal c4458M c4458S 2) c4458t.values = true := by
  decide +kernel
noncomputable def c4458 : VerifiedNonhalting4 := ⟨c4458M,
  GhostNGram.check_neverHalts c4458M c4458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4458t_closed)⟩
noncomputable def c4459M : Machine 4 := unpackMachine4 12559844477
noncomputable def c4459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc4f0ccfc33003ccf03c0300c000c000f0303c030cc
noncomputable def c4459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0033c00cc30f33003bc00e3cfc7f3f1300c800ce
noncomputable def c4459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c4459tl c4459tr
noncomputable def c4459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c4459t⟩
theorem c4459tl_closed : every (GhostNGram.checkLocal c4459M c4459S 2) c4459tl.values = true := by
  decide +kernel
theorem c4459tr_closed : every (GhostNGram.checkLocal c4459M c4459S 2) c4459tr.values = true := by
  decide +kernel
theorem c4459t_closed : every (GhostNGram.checkLocal c4459M c4459S 2) c4459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c4459tl c4459tr (by decide +kernel) c4459tl_closed c4459tr_closed
noncomputable def c4459 : VerifiedNonhalting4 := ⟨c4459M,
  GhostNGram.check_neverHalts c4459M c4459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4459t_closed)⟩
noncomputable def c4460M : Machine 4 := unpackMachine4 18959844477
noncomputable def c4460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f303cccf33fcc33300ccc3330f000c00f03033ccc
noncomputable def c4460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf300fcc33c33803333cc00ec03bff1cfc4ff1c0c80ce
noncomputable def c4460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4460tl c4460tr
noncomputable def c4460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4460t⟩
theorem c4460tl_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460tl.values = true := by
  decide +kernel
theorem c4460tr_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460tr.values = true := by
  decide +kernel
theorem c4460t_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4460tl c4460tr (by decide +kernel) c4460tl_closed c4460tr_closed
noncomputable def c4460 : VerifiedNonhalting4 := ⟨c4460M,
  GhostNGram.check_neverHalts c4460M c4460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4460t_closed)⟩
noncomputable def c4461M : Machine 4 := unpackMachine4 21519844477
noncomputable def c4461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf3330f000c00f030303cc
noncomputable def c4461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf300ff0ce00cccf3c0cb00ecfc4ff1ffc40ce
noncomputable def c4461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4461tl c4461tr
noncomputable def c4461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4461t⟩
theorem c4461tl_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461tl.values = true := by
  decide +kernel
theorem c4461tr_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461tr.values = true := by
  decide +kernel
theorem c4461t_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4461tl c4461tr (by decide +kernel) c4461tl_closed c4461tr_closed
noncomputable def c4461 : VerifiedNonhalting4 := ⟨c4461M,
  GhostNGram.check_neverHalts c4461M c4461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4461t_closed)⟩
noncomputable def c4462M : Machine 4 := unpackMachine4 22799844477
noncomputable def c4462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce33cc0f100c0c0c0f33032
noncomputable def c4462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4462t⟩
theorem c4462t_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462t.values = true := by
  decide +kernel
noncomputable def c4462 : VerifiedNonhalting4 := ⟨c4462M,
  GhostNGram.check_neverHalts c4462M c4462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4462t_closed)⟩
noncomputable def c4463M : Machine 4 := unpackMachine4 24079844477
noncomputable def c4463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcc0ff3003cc000c00ff00c03033cc
noncomputable def c4463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3380ff233fc803f2300c800f2303c8c3f2
noncomputable def c4463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4463tll c4463tlr
noncomputable def c4463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03f30cfcccfce00f38c3ce03f3830f3
noncomputable def c4463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff03ff03fff00ff000ff003f003fc03ff
noncomputable def c4463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c4463trl c4463trr
noncomputable def c4463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c4463tl c4463tr
noncomputable def c4463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4463t⟩
theorem c4463tll_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463tll.values = true := by
  decide +kernel
theorem c4463tlr_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463tlr.values = true := by
  decide +kernel
theorem c4463tl_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4463tll c4463tlr (by decide +kernel) c4463tll_closed c4463tlr_closed
theorem c4463trl_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463trl.values = true := by
  decide +kernel
theorem c4463trr_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463trr.values = true := by
  decide +kernel
theorem c4463tr_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c4463trl c4463trr (by decide +kernel) c4463trl_closed c4463trr_closed
theorem c4463t_closed : every (GhostNGram.checkLocal c4463M c4463S 2) c4463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c4463tl c4463tr (by decide +kernel) c4463tl_closed c4463tr_closed
noncomputable def c4463 : VerifiedNonhalting4 := ⟨c4463M,
  GhostNGram.check_neverHalts c4463M c4463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4463t_closed)⟩
noncomputable def c4464M : Machine 4 := unpackMachine4 1046244477
noncomputable def c4464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3033b0f2cfc83cec0c83cc03c4c0c00c03303c33332
noncomputable def c4464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4464t⟩
theorem c4464t_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464t.values = true := by
  decide +kernel
noncomputable def c4464 : VerifiedNonhalting4 := ⟨c4464M,
  GhostNGram.check_neverHalts c4464M c4464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4464t_closed)⟩
noncomputable def c4465M : Machine 4 := unpackMachine4 1049508477
noncomputable def c4465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c4465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c43313cc4fcc3c30ccc0f30031
noncomputable def c4465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c4465tll c4465tlr
noncomputable def c4465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f20ccb332c3c8fcd0334ccd0f37032
noncomputable def c4465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf380f333cf0ce0c3b30e03383ce
noncomputable def c4465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4465trl c4465trr
noncomputable def c4465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4465tl c4465tr
noncomputable def c4465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4465t⟩
theorem c4465tll_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tll.values = true := by
  decide +kernel
theorem c4465tlr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tlr.values = true := by
  decide +kernel
theorem c4465tl_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c4465tll c4465tlr (by decide +kernel) c4465tll_closed c4465tlr_closed
theorem c4465trl_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465trl.values = true := by
  decide +kernel
theorem c4465trr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465trr.values = true := by
  decide +kernel
theorem c4465tr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4465trl c4465trr (by decide +kernel) c4465trl_closed c4465trr_closed
theorem c4465t_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4465tl c4465tr (by decide +kernel) c4465tl_closed c4465tr_closed
noncomputable def c4465 : VerifiedNonhalting4 := ⟨c4465M,
  GhostNGram.check_neverHalts c4465M c4465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4465t_closed)⟩
noncomputable def c4466M : Machine 4 := unpackMachine4 1049588477
noncomputable def c4466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4f313f30ccc0f30c31ffc03f03fc0cf000c3c30f3c0c0c
noncomputable def c4466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc3ce033b0cecf3b0320fc83fd0fc4cfd3ff700e
noncomputable def c4466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4466tl c4466tr
noncomputable def c4466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4466t⟩
theorem c4466tl_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466tl.values = true := by
  decide +kernel
theorem c4466tr_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466tr.values = true := by
  decide +kernel
theorem c4466t_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4466tl c4466tr (by decide +kernel) c4466tl_closed c4466tr_closed
noncomputable def c4466 : VerifiedNonhalting4 := ⟨c4466M,
  GhostNGram.check_neverHalts c4466M c4466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4466t_closed)⟩
noncomputable def c4467M : Machine 4 := unpackMachine4 2332644477
noncomputable def c4467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc8c320cc803203c43f1c0c83cc3c30ccc30300300fc000c0c30fcc
noncomputable def c4467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0fccff303cc3cecf38cf3033b00ecc383f203cb0f2cfcb0ce
noncomputable def c4467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4467tl c4467tr
noncomputable def c4467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4467t⟩
theorem c4467tl_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467tl.values = true := by
  decide +kernel
theorem c4467tr_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467tr.values = true := by
  decide +kernel
theorem c4467t_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4467tl c4467tr (by decide +kernel) c4467tl_closed c4467tr_closed
noncomputable def c4467 : VerifiedNonhalting4 := ⟨c4467M,
  GhostNGram.check_neverHalts c4467M c4467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4467t_closed)⟩
noncomputable def c4468M : Machine 4 := unpackMachine4 4892644477
noncomputable def c4468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb332c0c83f100c8c323f30ccc0f30c0c00c03f03c300f1
noncomputable def c4468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0cf03cc3cecf38cf3033830ecc3800ec3cb3f2c03b0ce
noncomputable def c4468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4468tl c4468tr
noncomputable def c4468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4468t⟩
theorem c4468tl_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468tl.values = true := by
  decide +kernel
theorem c4468tr_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468tr.values = true := by
  decide +kernel
theorem c4468t_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4468tl c4468tr (by decide +kernel) c4468tl_closed c4468tr_closed
noncomputable def c4468 : VerifiedNonhalting4 := ⟨c4468M,
  GhostNGram.check_neverHalts c4468M c4468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4468t_closed)⟩
noncomputable def c4469M : Machine 4 := unpackMachine4 6172644477
noncomputable def c4469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cb3323cc8c320fc70320cc8fcc33303cc303003003c03f03c300f1
noncomputable def c4469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f0fcc0f333ccff300cc3cecf380cec03b30ec338333
noncomputable def c4469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4469tl c4469tr
noncomputable def c4469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4469t⟩
theorem c4469tl_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469tl.values = true := by
  decide +kernel
theorem c4469tr_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469tr.values = true := by
  decide +kernel
theorem c4469t_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4469tl c4469tr (by decide +kernel) c4469tl_closed c4469tr_closed
noncomputable def c4469 : VerifiedNonhalting4 := ⟨c4469M,
  GhostNGram.check_neverHalts c4469M c4469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4469t_closed)⟩
noncomputable def c4470M : Machine 4 := unpackMachine4 8732644477
noncomputable def c4470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc320cc83f13f300f1c0c8f0c33303f000c033030303cc
noncomputable def c4470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3033c0f30f3b3ce33cf30e033b3f23ccb0f2c03b0ce
noncomputable def c4470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4470tl c4470tr
noncomputable def c4470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4470t⟩
theorem c4470tl_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470tl.values = true := by
  decide +kernel
theorem c4470tr_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470tr.values = true := by
  decide +kernel
theorem c4470t_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4470tl c4470tr (by decide +kernel) c4470tl_closed c4470tr_closed
noncomputable def c4470 : VerifiedNonhalting4 := ⟨c4470M,
  GhostNGram.check_neverHalts c4470M c4470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4470t_closed)⟩
noncomputable def c4471M : Machine 4 := unpackMachine4 11292644477
noncomputable def c4471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0cfcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4471tl c4471tr
noncomputable def c4471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4471t⟩
theorem c4471tl_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471tl.values = true := by
  decide +kernel
theorem c4471tr_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471tr.values = true := by
  decide +kernel
theorem c4471t_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4471tl c4471tr (by decide +kernel) c4471tl_closed c4471tr_closed
noncomputable def c4471 : VerifiedNonhalting4 := ⟨c4471M,
  GhostNGram.check_neverHalts c4471M c4471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4471t_closed)⟩
noncomputable def c4472M : Machine 4 := unpackMachine4 12572644477
noncomputable def c4472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb332c0c80f10fc4c320f30f0c33303f000c00f03030fcc
noncomputable def c4472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3033c0f3cf3833333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4472tl c4472tr
noncomputable def c4472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4472t⟩
theorem c4472tl_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tl.values = true := by
  decide +kernel
theorem c4472tr_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tr.values = true := by
  decide +kernel
theorem c4472t_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4472tl c4472tr (by decide +kernel) c4472tl_closed c4472tr_closed
noncomputable def c4472 : VerifiedNonhalting4 := ⟨c4472M,
  GhostNGram.check_neverHalts c4472M c4472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4472t_closed)⟩
noncomputable def c4473M : Machine 4 := unpackMachine4 15132644477
noncomputable def c4473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0ffcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4473tl c4473tr
noncomputable def c4473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4473t⟩
theorem c4473tl_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473tl.values = true := by
  decide +kernel
theorem c4473tr_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473tr.values = true := by
  decide +kernel
theorem c4473t_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4473tl c4473tr (by decide +kernel) c4473tl_closed c4473tr_closed
noncomputable def c4473 : VerifiedNonhalting4 := ⟨c4473M,
  GhostNGram.check_neverHalts c4473M c4473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4473t_closed)⟩
noncomputable def c4474M : Machine 4 := unpackMachine4 17692644477
noncomputable def c4474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb332c0c83f100c8c323f30ccc0f30c0c00c03f03c300f1
noncomputable def c4474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ff03cc3cecf38cf3033b30e3c3b00ecfc800e303b0ce
noncomputable def c4474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4474tl c4474tr
noncomputable def c4474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4474t⟩
theorem c4474tl_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474tl.values = true := by
  decide +kernel
theorem c4474tr_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474tr.values = true := by
  decide +kernel
theorem c4474t_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4474tl c4474tr (by decide +kernel) c4474tl_closed c4474tr_closed
noncomputable def c4474 : VerifiedNonhalting4 := ⟨c4474M,
  GhostNGram.check_neverHalts c4474M c4474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4474t_closed)⟩
noncomputable def c4475M : Machine 4 := unpackMachine4 18972644477
noncomputable def c4475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc8f32c3c8332c0c8c32ccc80f10f30fcc3c300300fc0c0c33303f1
noncomputable def c4475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3fcccf3f3cfff3fccf3cef0cf0cecc380ce0f380f3
noncomputable def c4475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4475tl c4475tr
noncomputable def c4475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4475t⟩
theorem c4475tl_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475tl.values = true := by
  decide +kernel
theorem c4475tr_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475tr.values = true := by
  decide +kernel
theorem c4475t_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4475tl c4475tr (by decide +kernel) c4475tl_closed c4475tr_closed
noncomputable def c4475 : VerifiedNonhalting4 := ⟨c4475M,
  GhostNGram.check_neverHalts c4475M c4475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4475t_closed)⟩
noncomputable def c4476M : Machine 4 := unpackMachine4 21532644477
noncomputable def c4476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0ffcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4476tl c4476tr
noncomputable def c4476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4476t⟩
theorem c4476tl_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476tl.values = true := by
  decide +kernel
theorem c4476tr_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476tr.values = true := by
  decide +kernel
theorem c4476t_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4476tl c4476tr (by decide +kernel) c4476tl_closed c4476tr_closed
noncomputable def c4476 : VerifiedNonhalting4 := ⟨c4476M,
  GhostNGram.check_neverHalts c4476M c4476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4476t_closed)⟩
noncomputable def c4477M : Machine 4 := unpackMachine4 22812644477
noncomputable def c4477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0ffcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c4477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4477tl c4477tr
noncomputable def c4477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4477t⟩
theorem c4477tl_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477tl.values = true := by
  decide +kernel
theorem c4477tr_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477tr.values = true := by
  decide +kernel
theorem c4477t_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4477tl c4477tr (by decide +kernel) c4477tl_closed c4477tr_closed
noncomputable def c4477 : VerifiedNonhalting4 := ⟨c4477M,
  GhostNGram.check_neverHalts c4477M c4477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4477t_closed)⟩
noncomputable def c4478M : Machine 4 := unpackMachine4 24092644477
noncomputable def c4478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f3230c83f1c0c83323f30ccc0f30c0c00c03f03c300f1
noncomputable def c4478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff303fccf3cf380f30fcc0cec33b00e0fcb3f2cc383ce
noncomputable def c4478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4478tl c4478tr
noncomputable def c4478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4478t⟩
theorem c4478tl_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tl.values = true := by
  decide +kernel
theorem c4478tr_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tr.values = true := by
  decide +kernel
theorem c4478t_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4478tl c4478tr (by decide +kernel) c4478tl_closed c4478tr_closed
noncomputable def c4478 : VerifiedNonhalting4 := ⟨c4478M,
  GhostNGram.check_neverHalts c4478M c4478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4478t_closed)⟩
noncomputable def c4479M : Machine 4 := unpackMachine4 25372644477
noncomputable def c4479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03203c43f130c8ccc0f30c0c00c03f03c30fcc
noncomputable def c4479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff303fccf3cf380f30fcc0cec33b00ec3cb3f2cc383ce
noncomputable def c4479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4479tl c4479tr
noncomputable def c4479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4479t⟩
theorem c4479tl_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tl.values = true := by
  decide +kernel
theorem c4479tr_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tr.values = true := by
  decide +kernel
theorem c4479t_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4479tl c4479tr (by decide +kernel) c4479tl_closed c4479tr_closed
noncomputable def c4479 : VerifiedNonhalting4 := ⟨c4479M,
  GhostNGram.check_neverHalts c4479M c4479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4479t_closed)⟩
noncomputable def c4480M : Machine 4 := unpackMachine4 1055844477
noncomputable def c4480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cb3f2c0c80f10fc73320f300cc3330c0c00c00f03c30fcc
noncomputable def c4480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc33300ccc333ccf0ce0f3b30ec03830e033b3ce
noncomputable def c4480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4480tl c4480tr
noncomputable def c4480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4480t⟩
theorem c4480tl_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480tl.values = true := by
  decide +kernel
theorem c4480tr_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480tr.values = true := by
  decide +kernel
theorem c4480t_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4480tl c4480tr (by decide +kernel) c4480tl_closed c4480tr_closed
noncomputable def c4480 : VerifiedNonhalting4 := ⟨c4480M,
  GhostNGram.check_neverHalts c4480M c4480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4480t_closed)⟩
noncomputable def c4481M : Machine 4 := unpackMachine4 1062244477
noncomputable def c4481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c80fe0f3003030300f1
noncomputable def c4481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4481t⟩
theorem c4481t_closed : every (GhostNGram.checkLocal c4481M c4481S 1) c4481t.values = true := by
  decide +kernel
noncomputable def c4481 : VerifiedNonhalting4 := ⟨c4481M,
  GhostNGram.check_neverHalts c4481M c4481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4481t_closed)⟩
noncomputable def c4482M : Machine 4 := unpackMachine4 1065508477
noncomputable def c4482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f1ff30c31c3c43cccf30c0c00c3c30f030fcc
noncomputable def c4482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0fe3cfbf3ec3fb03e0cfb0323337ccd00fb33e
noncomputable def c4482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4482tl c4482tr
noncomputable def c4482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4482t⟩
theorem c4482tl_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482tl.values = true := by
  decide +kernel
theorem c4482tr_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482tr.values = true := by
  decide +kernel
theorem c4482t_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4482tl c4482tr (by decide +kernel) c4482tl_closed c4482tr_closed
noncomputable def c4482 : VerifiedNonhalting4 := ⟨c4482M,
  GhostNGram.check_neverHalts c4482M c4482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4482t_closed)⟩
noncomputable def c4483M : Machine 4 := unpackMachine4 1065588477
noncomputable def c4483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf03203f80f100c0c0c0f30c3d
noncomputable def c4483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4483t⟩
theorem c4483t_closed : every (GhostNGram.checkLocal c4483M c4483S 1) c4483t.values = true := by
  decide +kernel
noncomputable def c4483 : VerifiedNonhalting4 := ⟨c4483M,
  GhostNGram.check_neverHalts c4483M c4483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4483t_closed)⟩
noncomputable def c4484M : Machine 4 := unpackMachine4 4908644477
noncomputable def c4484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb0f1c0cb3cc00c0c0c0f300f1
noncomputable def c4484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33c0fe00fb03e30f8cf3
noncomputable def c4484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4484tl c4484tr
noncomputable def c4484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4484t⟩
theorem c4484tl_closed : every (GhostNGram.checkLocal c4484M c4484S 1) c4484tl.values = true := by
  decide +kernel
theorem c4484tr_closed : every (GhostNGram.checkLocal c4484M c4484S 1) c4484tr.values = true := by
  decide +kernel
theorem c4484t_closed : every (GhostNGram.checkLocal c4484M c4484S 1) c4484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4484tl c4484tr (by decide +kernel) c4484tl_closed c4484tr_closed
noncomputable def c4484 : VerifiedNonhalting4 := ⟨c4484M,
  GhostNGram.check_neverHalts c4484M c4484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4484t_closed)⟩
noncomputable def c4485M : Machine 4 := unpackMachine4 6188644477
noncomputable def c4485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f1ff300f10fc73ccf3303cc303003003c30f03330fcc
noncomputable def c4485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfc03fcf3003c0cf00cc0fec3fb03e30cbc3230f8cf3
noncomputable def c4485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4485tl c4485tr
noncomputable def c4485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4485t⟩
theorem c4485tl_closed : every (GhostNGram.checkLocal c4485M c4485S 1) c4485tl.values = true := by
  decide +kernel
theorem c4485tr_closed : every (GhostNGram.checkLocal c4485M c4485S 1) c4485tr.values = true := by
  decide +kernel
theorem c4485t_closed : every (GhostNGram.checkLocal c4485M c4485S 1) c4485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4485tl c4485tr (by decide +kernel) c4485tl_closed c4485tr_closed
noncomputable def c4485 : VerifiedNonhalting4 := ⟨c4485M,
  GhostNGram.check_neverHalts c4485M c4485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4485t_closed)⟩
noncomputable def c4486M : Machine 4 := unpackMachine4 8748644477
noncomputable def c4486tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a247cb657112b80f494494ae03d25100541f2d95c000a7cb50b00001f2d5b800000000600002800040c000003b5c50a8b80f4944
noncomputable def c4486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2578800089ebc620000e09d78800038245e2000227800065ab28194a47cb657000700f495c0000000ca040540000382
noncomputable def c4486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1179269650780) c4486tll c4486tlr
noncomputable def c4486trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8b80078e603a4001f3491790007cd295e4001f34912900f9bb6001c001eed805400f9bb62a2403e6eda52900f9bb6
noncomputable def c4486trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x252b80f96cb001c03e5b2ca8b80f96cb44ae03e5b2e5788007a4794ae001e39800280076a345e2001e91c0eb8007a47
noncomputable def c4486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1179908077798) c4486trl c4486trr
noncomputable def c4486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63216552094) c4486tl c4486tr
noncomputable def c4486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cb40038000), (unpackWindows 13 3 5 0x4a5744ae075ca8bca5244a4544a578a2f1001c02a00028000), c4486t⟩
theorem c4486tll_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tll.values = true := by
  decide +kernel
theorem c4486tlr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tlr.values = true := by
  decide +kernel
theorem c4486tl_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1179269650780) c4486tll c4486tlr (by decide +kernel) c4486tll_closed c4486tlr_closed
theorem c4486trl_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486trl.values = true := by
  decide +kernel
theorem c4486trr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486trr.values = true := by
  decide +kernel
theorem c4486tr_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1179908077798) c4486trl c4486trr (by decide +kernel) c4486trl_closed c4486trr_closed
theorem c4486t_closed : every (GhostNGram.checkLocal c4486M c4486S 2) c4486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63216552094) c4486tl c4486tr (by decide +kernel) c4486tl_closed c4486tr_closed
noncomputable def c4486 : VerifiedNonhalting4 := ⟨c4486M,
  GhostNGram.check_neverHalts c4486M c4486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4486t_closed)⟩
noncomputable def c4487M : Machine 4 := unpackMachine4 11308644477
noncomputable def c4487tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x352328101540000e0800000ef8140000000ca040001d23281000a0001430002c8e950c0000000060000048e9180000186a4600002e1a950c
noncomputable def c4487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1fb86c256ebdc37b28aad9fb8ab62ab7dee2ad80080007dbe0154d91f698055770dda6000186c8e0810d8000a9e2ab786caa78002f7b86aa
noncomputable def c4487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317805945730) c4487tll c4487tlr
noncomputable def c4487trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5537b8bee0155dee2fb95baf7bdee22aafdef7b8800800f8bee2aae7ef7b895bab7bdee256ea03f7b88aabe1bdee256ea7ef7b88aabb7bdee2
noncomputable def c4487trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155def717caadf7bdc57002003f717c05537bdc5f0436001f15caade1bdc570001dc3520c000770d917000a001deacaad9fbdc57
noncomputable def c4487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56915075) c4487trl c4487trr
noncomputable def c4487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71806516962) c4487tl c4487tr
noncomputable def c4487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3bdeb7bd3f7b86f407ef7b83f7186cbb86e1a991d2d91c0038000), (unpackWindows 6 3 5 0x10d955b002002a80028000), c4487t⟩
theorem c4487tll_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tll.values = true := by
  decide +kernel
theorem c4487tlr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tlr.values = true := by
  decide +kernel
theorem c4487tl_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317805945730) c4487tll c4487tlr (by decide +kernel) c4487tll_closed c4487tlr_closed
theorem c4487trl_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487trl.values = true := by
  decide +kernel
theorem c4487trr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487trr.values = true := by
  decide +kernel
theorem c4487tr_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56915075) c4487trl c4487trr (by decide +kernel) c4487trl_closed c4487trr_closed
theorem c4487t_closed : every (GhostNGram.checkLocal c4487M c4487S 2) c4487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71806516962) c4487tl c4487tr (by decide +kernel) c4487tl_closed c4487tr_closed
noncomputable def c4487 : VerifiedNonhalting4 := ⟨c4487M,
  GhostNGram.check_neverHalts c4487M c4487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4487t_closed)⟩
noncomputable def c4488M : Machine 4 := unpackMachine4 12588644477
noncomputable def c4488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0c8f032330c8c032003c403f1cc0c83ccc0c3300ccc0c0300030003c00cf00f03003cc
noncomputable def c4488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f20cfcb33f2cf3c8f0f20f3c8fcf20c3cb3f323fcc8f33230ccb333233ccb30f2
noncomputable def c4488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c4488tll c4488tlr
noncomputable def c4488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc0cfe030cc3f3e03cf8cf3e003f8c33e0f0f8033e0c0fb3ff23ffc8c03e330f8333e
noncomputable def c4488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf03f3ccfcf30f3c3ccf00f3c33cf0c33c0f0f3033c3cf30fccc30f300c3ccccf
noncomputable def c4488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c4488trl c4488trr
noncomputable def c4488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c4488tl c4488tr
noncomputable def c4488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c4488t⟩
theorem c4488tll_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tll.values = true := by
  decide +kernel
theorem c4488tlr_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tlr.values = true := by
  decide +kernel
theorem c4488tl_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c4488tll c4488tlr (by decide +kernel) c4488tll_closed c4488tlr_closed
theorem c4488trl_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488trl.values = true := by
  decide +kernel
theorem c4488trr_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488trr.values = true := by
  decide +kernel
theorem c4488tr_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c4488trl c4488trr (by decide +kernel) c4488trl_closed c4488trr_closed
theorem c4488t_closed : every (GhostNGram.checkLocal c4488M c4488S 2) c4488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c4488tl c4488tr (by decide +kernel) c4488tl_closed c4488tr_closed
noncomputable def c4488 : VerifiedNonhalting4 := ⟨c4488M,
  GhostNGram.check_neverHalts c4488M c4488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4488t_closed)⟩
noncomputable def c4489M : Machine 4 := unpackMachine4 15148644477
noncomputable def c4489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c0c0cf0333cc
noncomputable def c4489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ff0fef0c8c3e03f8cf3
noncomputable def c4489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4489tl c4489tr
noncomputable def c4489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4489t⟩
theorem c4489tl_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489tl.values = true := by
  decide +kernel
theorem c4489tr_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489tr.values = true := by
  decide +kernel
theorem c4489t_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4489tl c4489tr (by decide +kernel) c4489tl_closed c4489tr_closed
noncomputable def c4489 : VerifiedNonhalting4 := ⟨c4489M,
  GhostNGram.check_neverHalts c4489M c4489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4489t_closed)⟩
noncomputable def c4490M : Machine 4 := unpackMachine4 17708644477
noncomputable def c4490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ff300f1c3c73cc00c0c0c0f30fcc
noncomputable def c4490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ff0fe30fbc3e03f8cf3
noncomputable def c4490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4490tl c4490tr
noncomputable def c4490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4490t⟩
theorem c4490tl_closed : every (GhostNGram.checkLocal c4490M c4490S 1) c4490tl.values = true := by
  decide +kernel
theorem c4490tr_closed : every (GhostNGram.checkLocal c4490M c4490S 1) c4490tr.values = true := by
  decide +kernel
theorem c4490t_closed : every (GhostNGram.checkLocal c4490M c4490S 1) c4490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4490tl c4490tr (by decide +kernel) c4490tl_closed c4490tr_closed
noncomputable def c4490 : VerifiedNonhalting4 := ⟨c4490M,
  GhostNGram.check_neverHalts c4490M c4490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4490t_closed)⟩
noncomputable def c4491M : Machine 4 := unpackMachine4 18988644477
noncomputable def c4491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0cb0f1ff300f1c0c83cccf30ccc00c0c0cf330fcc
noncomputable def c4491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fc0ffc3fccf3f3cf0fe30f80fef0ccc3f
noncomputable def c4491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4491tl c4491tr
noncomputable def c4491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4491t⟩
theorem c4491tl_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491tl.values = true := by
  decide +kernel
theorem c4491tr_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491tr.values = true := by
  decide +kernel
theorem c4491t_closed : every (GhostNGram.checkLocal c4491M c4491S 1) c4491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4491tl c4491tr (by decide +kernel) c4491tl_closed c4491tr_closed
noncomputable def c4491 : VerifiedNonhalting4 := ⟨c4491M,
  GhostNGram.check_neverHalts c4491M c4491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4491t_closed)⟩
noncomputable def c4492M : Machine 4 := unpackMachine4 21548644477
noncomputable def c4492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f8cf303c703200c0c0c0f33c32
noncomputable def c4492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4492t⟩
theorem c4492t_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492t.values = true := by
  decide +kernel
noncomputable def c4492 : VerifiedNonhalting4 := ⟨c4492M,
  GhostNGram.check_neverHalts c4492M c4492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4492t_closed)⟩
noncomputable def c4493M : Machine 4 := unpackMachine4 24108644477
noncomputable def c4493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ec3c7032f0c8fccff303cc00c0c0ccf300f1
noncomputable def c4493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe33cfcf30ffb3fec3f8cfef3f8ffe
noncomputable def c4493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4493tl c4493tr
noncomputable def c4493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4493t⟩
theorem c4493tl_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tl.values = true := by
  decide +kernel
theorem c4493tr_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tr.values = true := by
  decide +kernel
theorem c4493t_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4493tl c4493tr (by decide +kernel) c4493tl_closed c4493tr_closed
noncomputable def c4493 : VerifiedNonhalting4 := ⟨c4493M,
  GhostNGram.check_neverHalts c4493M c4493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4493t_closed)⟩
noncomputable def c4494M : Machine 4 := unpackMachine4 25388644477
noncomputable def c4494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15078c66bab5a800079e0018001e6b80c9800079e64de0000e0ab5780003829d6a0001e780004563281000118ad8500000003281000b18ad0300000000180000118ac600002800040c000003ad8500540000382
noncomputable def c4494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x64ea78c6b180c99e31ac644ea78c6b1ab5a80f1ac664ea03c6b1a75a80f1ac62a2678c6b180c980f1ac6ad6a001eb18a8980f1ac664ea001eb1805446319ae001918c66b913a8007ac69d6a001eb1913a80f1ac6
noncomputable def c4494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1642273198) c4494tll c4494tlr
noncomputable def c4494trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15118c633eb5a80078bf001803c633c0c980078bf000078c56cc00046315b39d6a001e2fc00280075a39d6b18c6b1ab5ac631ac644eb18c6b1ab5a9e31ac62a2718c6b180c9c631ac664eb18c6b18002c6315a3
noncomputable def c4494trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad6b18c635d93ac6318d79d6b18c635c0c9c6318d7ad6a78c635ca89c6318d744eb18c635d93a9e318d7032678c635d13a9e318d7ad6a03c635d13a80f18d764ea03c635e75a80f18d72a2678c635e75a9e318d7
noncomputable def c4494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1684216015) c4494trl c4494trr
noncomputable def c4494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704384662214) c4494tl c4494tr
noncomputable def c4494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x23189e3101e318ac0038000), (unpackWindows 10 3 5 0x2b5aceb564ea89d40c99513001802a00028000), c4494t⟩
theorem c4494tll_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494tll.values = true := by
  decide +kernel
theorem c4494tlr_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494tlr.values = true := by
  decide +kernel
theorem c4494tl_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1642273198) c4494tll c4494tlr (by decide +kernel) c4494tll_closed c4494tlr_closed
theorem c4494trl_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494trl.values = true := by
  decide +kernel
theorem c4494trr_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494trr.values = true := by
  decide +kernel
theorem c4494tr_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1684216015) c4494trl c4494trr (by decide +kernel) c4494trl_closed c4494trr_closed
theorem c4494t_closed : every (GhostNGram.checkLocal c4494M c4494S 2) c4494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704384662214) c4494tl c4494tr (by decide +kernel) c4494tl_closed c4494tr_closed
noncomputable def c4494 : VerifiedNonhalting4 := ⟨c4494M,
  GhostNGram.check_neverHalts c4494M c4494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4494t_closed)⟩
noncomputable def c4495M : Machine 4 := unpackMachine4 2351844477
noncomputable def c4495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cf30fccff33c0c00c303030303cc
noncomputable def c4495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf3f3cc0fe33c7cf1c0cb0fe
noncomputable def c4495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4495tl c4495tr
noncomputable def c4495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4495t⟩
theorem c4495tl_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495tl.values = true := by
  decide +kernel
theorem c4495tr_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495tr.values = true := by
  decide +kernel
theorem c4495t_closed : every (GhostNGram.checkLocal c4495M c4495S 1) c4495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4495tl c4495tr (by decide +kernel) c4495tl_closed c4495tr_closed
noncomputable def c4495 : VerifiedNonhalting4 := ⟨c4495M,
  GhostNGram.check_neverHalts c4495M c4495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4495t_closed)⟩
noncomputable def c4496M : Machine 4 := unpackMachine4 4911844477
noncomputable def c4496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe33cc0f100c0c0c0f33032
noncomputable def c4496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4496t⟩
theorem c4496t_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496t.values = true := by
  decide +kernel
noncomputable def c4496 : VerifiedNonhalting4 := ⟨c4496M,
  GhostNGram.check_neverHalts c4496M c4496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4496t_closed)⟩
noncomputable def c4497M : Machine 4 := unpackMachine4 11311844477
noncomputable def c4497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3303c03e03f8c330f300f100c0c0c0333032
noncomputable def c4497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4497t⟩
theorem c4497t_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497t.values = true := by
  decide +kernel
noncomputable def c4497 : VerifiedNonhalting4 := ⟨c4497M,
  GhostNGram.check_neverHalts c4497M c4497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4497t_closed)⟩
noncomputable def c4498M : Machine 4 := unpackMachine4 12591844477
noncomputable def c4498tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1468ca0405500003822aa40066570055021995c0000000ca0400000ed71454a40026570002800050c00000000600000428d180000b0a35432529000995c
noncomputable def c4498tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaab8010cd3001c004297c00280076ab00000851aed52b8000cc32aa40042f9a52b8000483001c001eed80550214bb654a40002f980eb800081f
noncomputable def c4498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553626495910) c4498tl c4498tr
noncomputable def c4498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21400210a340038000), (unpackWindows 7 3 5 0x129495291552001c02a80028000), c4498t⟩
theorem c4498tl_closed : every (GhostNGram.checkLocal c4498M c4498S 2) c4498tl.values = true := by
  decide +kernel
theorem c4498tr_closed : every (GhostNGram.checkLocal c4498M c4498S 2) c4498tr.values = true := by
  decide +kernel
theorem c4498t_closed : every (GhostNGram.checkLocal c4498M c4498S 2) c4498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553626495910) c4498tl c4498tr (by decide +kernel) c4498tl_closed c4498tr_closed
noncomputable def c4498 : VerifiedNonhalting4 := ⟨c4498M,
  GhostNGram.check_neverHalts c4498M c4498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4498t_closed)⟩
noncomputable def c4499M : Machine 4 := unpackMachine4 17711844477
noncomputable def c4499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f1c0cbfcccf30fcc03c4cccf3300cc00c0c0cc3303cc
noncomputable def c4499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cfcf330ff0fe30cfc3e00fb03e03fbc33
noncomputable def c4499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4499tl c4499tr
noncomputable def c4499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4499t⟩
theorem c4499tl_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499tl.values = true := by
  decide +kernel
theorem c4499tr_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499tr.values = true := by
  decide +kernel
theorem c4499t_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4499tl c4499tr (by decide +kernel) c4499tl_closed c4499tr_closed
noncomputable def c4499 : VerifiedNonhalting4 := ⟨c4499M,
  GhostNGram.check_neverHalts c4499M c4499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4499t_closed)⟩
noncomputable def c4500M : Machine 4 := unpackMachine4 18991844477
noncomputable def c4500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43cccf330cc00c0c0c0330ccc
noncomputable def c4500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc3333cc0fec0c803ec0f8c33
noncomputable def c4500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4500tl c4500tr
noncomputable def c4500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4500t⟩
theorem c4500tl_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500tl.values = true := by
  decide +kernel
theorem c4500tr_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500tr.values = true := by
  decide +kernel
theorem c4500t_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4500tl c4500tr (by decide +kernel) c4500tl_closed c4500tr_closed
noncomputable def c4500 : VerifiedNonhalting4 := ⟨c4500M,
  GhostNGram.check_neverHalts c4500M c4500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4500t_closed)⟩
noncomputable def c4501M : Machine 4 := unpackMachine4 21551844477
noncomputable def c4501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf330fc03e03f8c330f300f100c0c0c0333032
noncomputable def c4501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4501t⟩
theorem c4501t_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501t.values = true := by
  decide +kernel
noncomputable def c4501 : VerifiedNonhalting4 := ⟨c4501M,
  GhostNGram.check_neverHalts c4501M c4501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4501t_closed)⟩
noncomputable def c4502M : Machine 4 := unpackMachine4 24111844477
noncomputable def c4502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe33cc0f100c0c0c0f33032
noncomputable def c4502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4502t⟩
theorem c4502t_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502t.values = true := by
  decide +kernel
noncomputable def c4502 : VerifiedNonhalting4 := ⟨c4502M,
  GhostNGram.check_neverHalts c4502M c4502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4502t_closed)⟩
noncomputable def c4503M : Machine 4 := unpackMachine4 25391844477
noncomputable def c4503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcc0ff3003cc000c00ff00c03033cc
noncomputable def c4503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc0ffe33ff803fe300c800fe303f8c3fe
noncomputable def c4503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4503tll c4503tlr
noncomputable def c4503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc00ff303fc303f0cfcc0ff30ffcf303f
noncomputable def c4503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfffccfff0ffff33ff00ffcc3ff0cffc0fff
noncomputable def c4503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209151) c4503trl c4503trr
noncomputable def c4503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c4503tl c4503tr
noncomputable def c4503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4503t⟩
theorem c4503tll_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503tll.values = true := by
  decide +kernel
theorem c4503tlr_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503tlr.values = true := by
  decide +kernel
theorem c4503tl_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4503tll c4503tlr (by decide +kernel) c4503tll_closed c4503tlr_closed
theorem c4503trl_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503trl.values = true := by
  decide +kernel
theorem c4503trr_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503trr.values = true := by
  decide +kernel
theorem c4503tr_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209151) c4503trl c4503trr (by decide +kernel) c4503trl_closed c4503trr_closed
theorem c4503t_closed : every (GhostNGram.checkLocal c4503M c4503S 2) c4503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c4503tl c4503tr (by decide +kernel) c4503tl_closed c4503tr_closed
noncomputable def c4503 : VerifiedNonhalting4 := ⟨c4503M,
  GhostNGram.check_neverHalts c4503M c4503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4503t_closed)⟩
noncomputable def c4504M : Machine 4 := unpackMachine4 1078308477
noncomputable def c4504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdc0c80f10f30fcc0fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c4504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30ffb3fe03cf33e03fb3f2cccb0f2c0fb0fe
noncomputable def c4504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4504tl c4504tr
noncomputable def c4504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4504t⟩
theorem c4504tl_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504tl.values = true := by
  decide +kernel
theorem c4504tr_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504tr.values = true := by
  decide +kernel
theorem c4504t_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4504tl c4504tr (by decide +kernel) c4504tl_closed c4504tr_closed
noncomputable def c4504 : VerifiedNonhalting4 := ⟨c4504M,
  GhostNGram.check_neverHalts c4504M c4504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4504t_closed)⟩
noncomputable def c4505M : Machine 4 := unpackMachine4 1078316477
noncomputable def c4505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10f34fcc33303cc03c4ff03030cf000c00f00fc0f0c
noncomputable def c4505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30ffb3fe0ccf33e03fb3f2cccb0f2c0fb0fe
noncomputable def c4505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4505tl c4505tr
noncomputable def c4505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4505t⟩
theorem c4505tl_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505tl.values = true := by
  decide +kernel
theorem c4505tr_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505tr.values = true := by
  decide +kernel
theorem c4505t_closed : every (GhostNGram.checkLocal c4505M c4505S 1) c4505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4505tl c4505tr (by decide +kernel) c4505tl_closed c4505tr_closed
noncomputable def c4505 : VerifiedNonhalting4 := ⟨c4505M,
  GhostNGram.check_neverHalts c4505M c4505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4505t_closed)⟩
noncomputable def c4506M : Machine 4 := unpackMachine4 1078388477
noncomputable def c4506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe33cc0fec0c83f2c0fb0fe
noncomputable def c4506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4506tl c4506tr
noncomputable def c4506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4506t⟩
theorem c4506tl_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506tl.values = true := by
  decide +kernel
theorem c4506tr_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506tr.values = true := by
  decide +kernel
theorem c4506t_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4506tl c4506tr (by decide +kernel) c4506tl_closed c4506tr_closed
noncomputable def c4506 : VerifiedNonhalting4 := ⟨c4506M,
  GhostNGram.check_neverHalts c4506M c4506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4506t_closed)⟩
noncomputable def c4507M : Machine 4 := unpackMachine4 1078396477
noncomputable def c4507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133303cc3f30ff000c0cf00fc0c0c
noncomputable def c4507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe33cc0fe0ff7032c0fb0fe
noncomputable def c4507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4507tl c4507tr
noncomputable def c4507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4507t⟩
theorem c4507tl_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tl.values = true := by
  decide +kernel
theorem c4507tr_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tr.values = true := by
  decide +kernel
theorem c4507t_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4507tl c4507tr (by decide +kernel) c4507tl_closed c4507tr_closed
noncomputable def c4507 : VerifiedNonhalting4 := ⟨c4507M,
  GhostNGram.check_neverHalts c4507M c4507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4507t_closed)⟩
noncomputable def c4508M : Machine 4 := unpackMachine4 1081444477
noncomputable def c4508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4fccff300f13333ccc00c0c0cf0303cc
noncomputable def c4508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303fb0fe33cf0320fc4ff1ffc703e
noncomputable def c4508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4508tl c4508tr
noncomputable def c4508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4508t⟩
theorem c4508tl_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508tl.values = true := by
  decide +kernel
theorem c4508tr_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508tr.values = true := by
  decide +kernel
theorem c4508t_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4508tl c4508tr (by decide +kernel) c4508tl_closed c4508tr_closed
noncomputable def c4508 : VerifiedNonhalting4 := ⟨c4508M,
  GhostNGram.check_neverHalts c4508M c4508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4508t_closed)⟩
noncomputable def c4509M : Machine 4 := unpackMachine4 2364644477
noncomputable def c4509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c8fcc03c43f10330ccc00c03f030303cc
noncomputable def c4509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3c3fecff8cf3c0f80fe0fc8ff200fb0fe
noncomputable def c4509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4509tl c4509tr
noncomputable def c4509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4509t⟩
theorem c4509tl_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509tl.values = true := by
  decide +kernel
theorem c4509tr_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509tr.values = true := by
  decide +kernel
theorem c4509t_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4509tl c4509tr (by decide +kernel) c4509tl_closed c4509tr_closed
noncomputable def c4509 : VerifiedNonhalting4 := ⟨c4509M,
  GhostNGram.check_neverHalts c4509M c4509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4509t_closed)⟩
noncomputable def c4510M : Machine 4 := unpackMachine4 4924644477
noncomputable def c4510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4510tl c4510tr
noncomputable def c4510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4510t⟩
theorem c4510tl_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510tl.values = true := by
  decide +kernel
theorem c4510tr_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510tr.values = true := by
  decide +kernel
theorem c4510t_closed : every (GhostNGram.checkLocal c4510M c4510S 1) c4510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4510tl c4510tr (by decide +kernel) c4510tl_closed c4510tr_closed
noncomputable def c4510 : VerifiedNonhalting4 := ⟨c4510M,
  GhostNGram.check_neverHalts c4510M c4510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4510t_closed)⟩
noncomputable def c4511M : Machine 4 := unpackMachine4 6204644477
noncomputable def c4511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f203c43f1c0c8ccc0f303f000c00f03030fcc
noncomputable def c4511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf30fcc00f0ffb3fec0f80fec3f8033
noncomputable def c4511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4511tl c4511tr
noncomputable def c4511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4511t⟩
theorem c4511tl_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511tl.values = true := by
  decide +kernel
theorem c4511tr_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511tr.values = true := by
  decide +kernel
theorem c4511t_closed : every (GhostNGram.checkLocal c4511M c4511S 1) c4511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4511tl c4511tr (by decide +kernel) c4511tl_closed c4511tr_closed
noncomputable def c4511 : VerifiedNonhalting4 := ⟨c4511M,
  GhostNGram.check_neverHalts c4511M c4511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4511t_closed)⟩
noncomputable def c4512M : Machine 4 := unpackMachine4 8764644477
noncomputable def c4512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3332c3c83f13f300f1c0c8f0c33303f000c033030303cc
noncomputable def c4512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3ccf30ffb3fe0fcf33e03f8ff20fcb3f2c0fb0fe
noncomputable def c4512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4512tl c4512tr
noncomputable def c4512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4512t⟩
theorem c4512tl_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512tl.values = true := by
  decide +kernel
theorem c4512tr_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512tr.values = true := by
  decide +kernel
theorem c4512t_closed : every (GhostNGram.checkLocal c4512M c4512S 1) c4512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4512tl c4512tr (by decide +kernel) c4512tl_closed c4512tr_closed
noncomputable def c4512 : VerifiedNonhalting4 := ⟨c4512M,
  GhostNGram.check_neverHalts c4512M c4512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4512t_closed)⟩
noncomputable def c4513M : Machine 4 := unpackMachine4 11324644477
noncomputable def c4513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf20cc83f1c0cb3323f30ccc0f30c0c00c03f03c300f1
noncomputable def c4513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3ccf3cff80f30fcc0fec3fb03ecfc8ff2ccf83fe
noncomputable def c4513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4513tl c4513tr
noncomputable def c4513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4513t⟩
theorem c4513tl_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513tl.values = true := by
  decide +kernel
theorem c4513tr_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513tr.values = true := by
  decide +kernel
theorem c4513t_closed : every (GhostNGram.checkLocal c4513M c4513S 1) c4513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4513tl c4513tr (by decide +kernel) c4513tl_closed c4513tr_closed
noncomputable def c4513 : VerifiedNonhalting4 := ⟨c4513M,
  GhostNGram.check_neverHalts c4513M c4513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4513t_closed)⟩
noncomputable def c4514M : Machine 4 := unpackMachine4 12604644477
noncomputable def c4514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c0c80f10fc73320f30f0c33303f000c00f03030fcc
noncomputable def c4514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3ccf3cff83330fcc0fec3fb03ecfc8ff2ccf83fe
noncomputable def c4514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4514tl c4514tr
noncomputable def c4514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4514t⟩
theorem c4514tl_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514tl.values = true := by
  decide +kernel
theorem c4514tr_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514tr.values = true := by
  decide +kernel
theorem c4514t_closed : every (GhostNGram.checkLocal c4514M c4514S 1) c4514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4514tl c4514tr (by decide +kernel) c4514tl_closed c4514tr_closed
noncomputable def c4514 : VerifiedNonhalting4 := ⟨c4514M,
  GhostNGram.check_neverHalts c4514M c4514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4514t_closed)⟩
noncomputable def c4515M : Machine 4 := unpackMachine4 15164644477
noncomputable def c4515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4515tl c4515tr
noncomputable def c4515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4515t⟩
theorem c4515tl_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515tl.values = true := by
  decide +kernel
theorem c4515tr_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515tr.values = true := by
  decide +kernel
theorem c4515t_closed : every (GhostNGram.checkLocal c4515M c4515S 1) c4515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4515tl c4515tr (by decide +kernel) c4515tl_closed c4515tr_closed
noncomputable def c4515 : VerifiedNonhalting4 := ⟨c4515M,
  GhostNGram.check_neverHalts c4515M c4515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4515t_closed)⟩
noncomputable def c4516M : Machine 4 := unpackMachine4 17724644477
noncomputable def c4516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc80f10fc703233303cc00c03f03030fcc
noncomputable def c4516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffe33cc3f333f83fec0f80fec3fb3fe
noncomputable def c4516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4516tl c4516tr
noncomputable def c4516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4516t⟩
theorem c4516tl_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516tl.values = true := by
  decide +kernel
theorem c4516tr_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516tr.values = true := by
  decide +kernel
theorem c4516t_closed : every (GhostNGram.checkLocal c4516M c4516S 1) c4516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4516tl c4516tr (by decide +kernel) c4516tl_closed c4516tr_closed
noncomputable def c4516 : VerifiedNonhalting4 := ⟨c4516M,
  GhostNGram.check_neverHalts c4516M c4516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4516t_closed)⟩
noncomputable def c4517M : Machine 4 := unpackMachine4 19004644477
noncomputable def c4517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff2f3c83f2c0c80f10fc4cf23f33ccc0f30c0c00c03f03333fcc
noncomputable def c4517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff33cf3fef0cf0fec0f80fe0ffbcf3
noncomputable def c4517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4517tl c4517tr
noncomputable def c4517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4517t⟩
theorem c4517tl_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517tl.values = true := by
  decide +kernel
theorem c4517tr_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517tr.values = true := by
  decide +kernel
theorem c4517t_closed : every (GhostNGram.checkLocal c4517M c4517S 1) c4517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4517tl c4517tr (by decide +kernel) c4517tl_closed c4517tr_closed
noncomputable def c4517 : VerifiedNonhalting4 := ⟨c4517M,
  GhostNGram.check_neverHalts c4517M c4517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4517t_closed)⟩
noncomputable def c4518M : Machine 4 := unpackMachine4 21564644477
noncomputable def c4518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4518tl c4518tr
noncomputable def c4518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4518t⟩
theorem c4518tl_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tl.values = true := by
  decide +kernel
theorem c4518tr_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518tr.values = true := by
  decide +kernel
theorem c4518t_closed : every (GhostNGram.checkLocal c4518M c4518S 1) c4518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4518tl c4518tr (by decide +kernel) c4518tl_closed c4518tr_closed
noncomputable def c4518 : VerifiedNonhalting4 := ⟨c4518M,
  GhostNGram.check_neverHalts c4518M c4518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4518t_closed)⟩
noncomputable def c4519M : Machine 4 := unpackMachine4 22844644477
noncomputable def c4519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4519tl c4519tr
noncomputable def c4519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4519t⟩
theorem c4519tl_closed : every (GhostNGram.checkLocal c4519M c4519S 1) c4519tl.values = true := by
  decide +kernel
theorem c4519tr_closed : every (GhostNGram.checkLocal c4519M c4519S 1) c4519tr.values = true := by
  decide +kernel
theorem c4519t_closed : every (GhostNGram.checkLocal c4519M c4519S 1) c4519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4519tl c4519tr (by decide +kernel) c4519tl_closed c4519tr_closed
noncomputable def c4519 : VerifiedNonhalting4 := ⟨c4519M,
  GhostNGram.check_neverHalts c4519M c4519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4519t_closed)⟩
noncomputable def c4520M : Machine 4 := unpackMachine4 24124644477
noncomputable def c4520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4520tl c4520tr
noncomputable def c4520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4520t⟩
theorem c4520tl_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520tl.values = true := by
  decide +kernel
theorem c4520tr_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520tr.values = true := by
  decide +kernel
theorem c4520t_closed : every (GhostNGram.checkLocal c4520M c4520S 1) c4520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4520tl c4520tr (by decide +kernel) c4520tl_closed c4520tr_closed
noncomputable def c4520 : VerifiedNonhalting4 := ⟨c4520M,
  GhostNGram.check_neverHalts c4520M c4520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4520t_closed)⟩
noncomputable def c4521M : Machine 4 := unpackMachine4 25404644477
noncomputable def c4521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc703233303cc00c03f03030fcc
noncomputable def c4521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c4521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4521tl c4521tr
noncomputable def c4521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4521t⟩
theorem c4521tl_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521tl.values = true := by
  decide +kernel
theorem c4521tr_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521tr.values = true := by
  decide +kernel
theorem c4521t_closed : every (GhostNGram.checkLocal c4521M c4521S 1) c4521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4521tl c4521tr (by decide +kernel) c4521tl_closed c4521tr_closed
noncomputable def c4521 : VerifiedNonhalting4 := ⟨c4521M,
  GhostNGram.check_neverHalts c4521M c4521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4521t_closed)⟩
noncomputable def c4522M : Machine 4 := unpackMachine4 1087844477
noncomputable def c4522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c4ccc00c03f030303cc
noncomputable def c4522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fec0f80fec3fb3fe
noncomputable def c4522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4522tl c4522tr
noncomputable def c4522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4522t⟩
theorem c4522tl_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522tl.values = true := by
  decide +kernel
theorem c4522tr_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522tr.values = true := by
  decide +kernel
theorem c4522t_closed : every (GhostNGram.checkLocal c4522M c4522S 1) c4522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4522tl c4522tr (by decide +kernel) c4522tl_closed c4522tr_closed
noncomputable def c4522 : VerifiedNonhalting4 := ⟨c4522M,
  GhostNGram.check_neverHalts c4522M c4522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4522t_closed)⟩
noncomputable def c4523M : Machine 4 := unpackMachine4 1103852477
noncomputable def c4523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c800e00cc0f100c0c0c03303cd
noncomputable def c4523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4523t⟩
theorem c4523t_closed : every (GhostNGram.checkLocal c4523M c4523S 1) c4523t.values = true := by
  decide +kernel
noncomputable def c4523 : VerifiedNonhalting4 := ⟨c4523M,
  GhostNGram.check_neverHalts c4523M c4523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4523t_closed)⟩
noncomputable def c4524M : Machine 4 := unpackMachine4 1135852477
noncomputable def c4524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc40cdcfc70f10fc4ff1f3330cc3330c0c00c000c03300f1
noncomputable def c4524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0f8c33c3cc032c0c8fcd0f373cdff3403e
noncomputable def c4524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4524tl c4524tr
noncomputable def c4524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4524t⟩
theorem c4524tl_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tl.values = true := by
  decide +kernel
theorem c4524tr_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524tr.values = true := by
  decide +kernel
theorem c4524t_closed : every (GhostNGram.checkLocal c4524M c4524S 1) c4524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4524tl c4524tr (by decide +kernel) c4524tl_closed c4524tr_closed
noncomputable def c4524 : VerifiedNonhalting4 := ⟨c4524M,
  GhostNGram.check_neverHalts c4524M c4524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4524t_closed)⟩
noncomputable def c4525M : Machine 4 := unpackMachine4 1091060477
noncomputable def c4525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0cd0f3703200c40f100c0c30303000d
noncomputable def c4525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4525t⟩
theorem c4525t_closed : every (GhostNGram.checkLocal c4525M c4525S 1) c4525t.values = true := by
  decide +kernel
noncomputable def c4525 : VerifiedNonhalting4 := ⟨c4525M,
  GhostNGram.check_neverHalts c4525M c4525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4525t_closed)⟩
noncomputable def c4526M : Machine 4 := unpackMachine4 3651076477
noncomputable def c4526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c803333cc00d00c0c0c03c43cd
noncomputable def c4526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4526t⟩
theorem c4526t_closed : every (GhostNGram.checkLocal c4526M c4526S 1) c4526t.values = true := by
  decide +kernel
noncomputable def c4526 : VerifiedNonhalting4 := ⟨c4526M,
  GhostNGram.check_neverHalts c4526M c4526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4526t_closed)⟩
noncomputable def c4527M : Machine 4 := unpackMachine4 6211076477
noncomputable def c4527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cccf3003c3cd00c0c0c03c7032
noncomputable def c4527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4527t⟩
theorem c4527t_closed : every (GhostNGram.checkLocal c4527M c4527S 1) c4527t.values = true := by
  decide +kernel
noncomputable def c4527 : VerifiedNonhalting4 := ⟨c4527M,
  GhostNGram.check_neverHalts c4527M c4527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4527t_closed)⟩
noncomputable def c4528M : Machine 4 := unpackMachine4 8771076477
noncomputable def c4528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cf0f2cfc8ff3c0c80f10f34c0c00c03303c33332
noncomputable def c4528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4528t⟩
theorem c4528t_closed : every (GhostNGram.checkLocal c4528M c4528S 1) c4528t.values = true := by
  decide +kernel
noncomputable def c4528 : VerifiedNonhalting4 := ⟨c4528M,
  GhostNGram.check_neverHalts c4528M c4528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4528t_closed)⟩
noncomputable def c4529M : Machine 4 := unpackMachine4 10051076477
noncomputable def c4529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703233cc33100c0cf030300f1
noncomputable def c4529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4529t⟩
theorem c4529t_closed : every (GhostNGram.checkLocal c4529M c4529S 1) c4529t.values = true := by
  decide +kernel
noncomputable def c4529 : VerifiedNonhalting4 := ⟨c4529M,
  GhostNGram.check_neverHalts c4529M c4529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4529t_closed)⟩
noncomputable def c4530M : Machine 4 := unpackMachine4 12611076477
noncomputable def c4530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cf3f20cccff3ccc83cdc0c8f0c00c0c0c03c70f2
noncomputable def c4530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4530t⟩
theorem c4530t_closed : every (GhostNGram.checkLocal c4530M c4530S 1) c4530t.values = true := by
  decide +kernel
noncomputable def c4530 : VerifiedNonhalting4 := ⟨c4530M,
  GhostNGram.check_neverHalts c4530M c4530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4530t_closed)⟩
noncomputable def c4531M : Machine 4 := unpackMachine4 15171076477
noncomputable def c4531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xffc0c8cf303c403030303cd
noncomputable def c4531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4531t⟩
theorem c4531t_closed : every (GhostNGram.checkLocal c4531M c4531S 1) c4531t.values = true := by
  decide +kernel
noncomputable def c4531 : VerifiedNonhalting4 := ⟨c4531M,
  GhostNGram.check_neverHalts c4531M c4531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4531t_closed)⟩
noncomputable def c4532M : Machine 4 := unpackMachine4 16451076477
noncomputable def c4532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd33c7cf130340f100c0c0cf0330f1
noncomputable def c4532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffcf303ff0333f37fcdc0c8cf3
noncomputable def c4532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4532tl c4532tr
noncomputable def c4532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4532t⟩
theorem c4532tl_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532tl.values = true := by
  decide +kernel
theorem c4532tr_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532tr.values = true := by
  decide +kernel
theorem c4532t_closed : every (GhostNGram.checkLocal c4532M c4532S 1) c4532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4532tl c4532tr (by decide +kernel) c4532tl_closed c4532tr_closed
noncomputable def c4532 : VerifiedNonhalting4 := ⟨c4532M,
  GhostNGram.check_neverHalts c4532M c4532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4532t_closed)⟩
noncomputable def c4533M : Machine 4 := unpackMachine4 19011076477
noncomputable def c4533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370cd33370f100c0c0c03c40cd
noncomputable def c4533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30fccf3c0c8c33f0cc03f
noncomputable def c4533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4533tl c4533tr
noncomputable def c4533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4533t⟩
theorem c4533tl_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533tl.values = true := by
  decide +kernel
theorem c4533tr_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533tr.values = true := by
  decide +kernel
theorem c4533t_closed : every (GhostNGram.checkLocal c4533M c4533S 1) c4533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4533tl c4533tr (by decide +kernel) c4533tl_closed c4533tr_closed
noncomputable def c4533 : VerifiedNonhalting4 := ⟨c4533M,
  GhostNGram.check_neverHalts c4533M c4533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4533t_closed)⟩
noncomputable def c4534M : Machine 4 := unpackMachine4 1091092477
noncomputable def c4534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3cccb0f2cfc80f10f34c0c00c03303c33032
noncomputable def c4534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4534t⟩
theorem c4534t_closed : every (GhostNGram.checkLocal c4534M c4534S 1) c4534t.values = true := by
  decide +kernel
noncomputable def c4534 : VerifiedNonhalting4 := ⟨c4534M,
  GhostNGram.check_neverHalts c4534M c4534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4534t_closed)⟩
noncomputable def c4535M : Machine 4 := unpackMachine4 1091100477
noncomputable def c4535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303c43cdc0c8c0c00c0cf03fc0331
noncomputable def c4535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4535t⟩
theorem c4535t_closed : every (GhostNGram.checkLocal c4535M c4535S 1) c4535t.values = true := by
  decide +kernel
noncomputable def c4535 : VerifiedNonhalting4 := ⟨c4535M,
  GhostNGram.check_neverHalts c4535M c4535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4535t_closed)⟩
noncomputable def c4536M : Machine 4 := unpackMachine4 1097508477
noncomputable def c4536tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000e3a4a06d288dd5b34b4a2d756cd23690000281b4a20001430002b5c7b2400000000602d228000180000a0001432d288007b34
noncomputable def c4536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x236900ed7452da4eab5d14b693aad8b98da4eab62e4b6900ed7458da4000e2e4b6900ed8b98da4000dc5400000ed7150000eab5c5636900ed8b9
noncomputable def c4536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784099981077) c4536tll c4536tlr
noncomputable def c4536trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b1daeaca946c76bab2805b55ae91e016c01bab2a51b006eaca000156b8e0a51b000091e01540000e0a5150000382000076b8e0805b1dae91e
noncomputable def c4536trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5d56dbb4a2d755b6ed2880076ab000a3755b6ed288dd56db946d56ba55800035c7483946d56bab2a51b006e956946c76ba55800280076ab
noncomputable def c4536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24517470922) c4536trl c4536trr
noncomputable def c4536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433428936517) c4536tl c4536tr
noncomputable def c4536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7546ead5ae3b5c01b9d5680ed6b8e001c0018000), (unpackWindows 7 3 5 0x128d805b46d22da569440028000), c4536t⟩
theorem c4536tll_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tll.values = true := by
  decide +kernel
theorem c4536tlr_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tlr.values = true := by
  decide +kernel
theorem c4536tl_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784099981077) c4536tll c4536tlr (by decide +kernel) c4536tll_closed c4536tlr_closed
theorem c4536trl_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536trl.values = true := by
  decide +kernel
theorem c4536trr_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536trr.values = true := by
  decide +kernel
theorem c4536tr_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24517470922) c4536trl c4536trr (by decide +kernel) c4536trl_closed c4536trr_closed
theorem c4536t_closed : every (GhostNGram.checkLocal c4536M c4536S 2) c4536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433428936517) c4536tl c4536tr (by decide +kernel) c4536tl_closed c4536tr_closed
noncomputable def c4536 : VerifiedNonhalting4 := ⟨c4536M,
  GhostNGram.check_neverHalts c4536M c4536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4536t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4537M : Machine 4 := unpackMachine4 1100708477
noncomputable def c4537tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069768007d64d52e001f5900569df3d642b5a001f591ad68007d6400000000600002800050c000af81f492ed68007d64
noncomputable def c4537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1baa00f9bf1a5da03e5ba754b80f96e9000af9e5ba5ad680f96e9000003be05405680f96e92b5a03e5ba6ed680f96e9
noncomputable def c4537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68063873) c4537tll c4537tlr
noncomputable def c4537trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ea8001f8fa97d0000a1ed538000287805d1df0a1e000077c0e09add0000a1e6ea80000e0afaa0000382a7280000e0aedd0000a1e
noncomputable def c4537trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d1df3cd3bb74001f34e97d0007cd3d538001f34cadd0007cd32b7403be9380003e07483000a001deadadd0007cd3
noncomputable def c4537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801549253058) c4537trl c4537trr
noncomputable def c4537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c4537tl c4537tr
noncomputable def c4537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xef99df001def81c0038000), (unpackWindows 15 3 5 0x1aa7297d5dba6b7456e805d6a976ea94bb6ed6b5ad2b5a02b40028000), c4537t⟩
theorem c4537tll_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tll.values = true := by
  decide +kernel
theorem c4537tlr_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tlr.values = true := by
  decide +kernel
theorem c4537tl_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68063873) c4537tll c4537tlr (by decide +kernel) c4537tll_closed c4537tlr_closed
theorem c4537trl_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537trl.values = true := by
  decide +kernel
theorem c4537trr_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537trr.values = true := by
  decide +kernel
theorem c4537tr_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801549253058) c4537trl c4537trr (by decide +kernel) c4537trl_closed c4537trr_closed
theorem c4537t_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c4537tl c4537tr (by decide +kernel) c4537tl_closed c4537tr_closed
noncomputable def c4537 : VerifiedNonhalting4 := ⟨c4537M,
  GhostNGram.check_neverHalts c4537M c4537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4537t_closed)⟩
noncomputable def c4538M : Machine 4 := unpackMachine4 1110308477
noncomputable def c4538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f34fcc03c43f13030f0c00c0c303cc0ccc
noncomputable def c4538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf0cecf380f3cfcb00e0ccb332c3cb30e
noncomputable def c4538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4538tl c4538tr
noncomputable def c4538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4538t⟩
theorem c4538tl_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538tl.values = true := by
  decide +kernel
theorem c4538tr_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538tr.values = true := by
  decide +kernel
theorem c4538t_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4538tl c4538tr (by decide +kernel) c4538tl_closed c4538tr_closed
noncomputable def c4538 : VerifiedNonhalting4 := ⟨c4538M,
  GhostNGram.check_neverHalts c4538M c4538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4538t_closed)⟩
noncomputable def c4539M : Machine 4 := unpackMachine4 1113508477
noncomputable def c4539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4f3103c40313330fcc30c4c0cf3c3ff03cc003030c3c30fcc0f0c
noncomputable def c4539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0f333cf0ce0c3b30ecf3b3f2cccb0f2c0c8ccd0f34fcd0ccb00e
noncomputable def c4539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4539tl c4539tr
noncomputable def c4539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4539t⟩
theorem c4539tl_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539tl.values = true := by
  decide +kernel
theorem c4539tr_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539tr.values = true := by
  decide +kernel
theorem c4539t_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4539tl c4539tr (by decide +kernel) c4539tl_closed c4539tr_closed
noncomputable def c4539 : VerifiedNonhalting4 := ⟨c4539M,
  GhostNGram.check_neverHalts c4539M c4539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4539t_closed)⟩
noncomputable def c4540M : Machine 4 := unpackMachine4 1119908477
noncomputable def c4540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320cc83f103343cd3330fcc00c0c0c3c300f1
noncomputable def c4540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc333ccc0f3cc3b0cec3cb3f2c03b3ce
noncomputable def c4540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4540tl c4540tr
noncomputable def c4540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4540t⟩
theorem c4540tl_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540tl.values = true := by
  decide +kernel
theorem c4540tr_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540tr.values = true := by
  decide +kernel
theorem c4540t_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4540tl c4540tr (by decide +kernel) c4540tl_closed c4540tr_closed
noncomputable def c4540 : VerifiedNonhalting4 := ⟨c4540M,
  GhostNGram.check_neverHalts c4540M c4540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4540t_closed)⟩
noncomputable def c4541M : Machine 4 := unpackMachine4 1129508477
noncomputable def c4541tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8da60000a06d388007b34b562001ecd2d58800050c00000000602d328000180000a0001430002b5c7b24
noncomputable def c4541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2daa03b62e636a80038b92da603b62e400000ed7150000e3a4a04b6980037158da6000dc54b6a80038b9
noncomputable def c4541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4541tll c4541tlr
noncomputable def c4541trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16c76ba67a71b000099eac6c000267ab1500003822daa03b5d1636a80ed74501540000e080001dae382
noncomputable def c4541trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb562001daac00035c7483000a001daae71b1daead69c6c01bab3ab1b006eace016c76bab5ab1b1daead6
noncomputable def c4541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24428079822) c4541trl c4541trr
noncomputable def c4541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433771034809) c4541tl c4541tr
noncomputable def c4541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xed700ed6b8e001c0018000), (unpackWindows 11 3 5 0x158da71b00b68daa5b5636996d3b56369c40028000), c4541t⟩
theorem c4541tll_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tll.values = true := by
  decide +kernel
theorem c4541tlr_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tlr.values = true := by
  decide +kernel
theorem c4541tl_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4541tll c4541tlr (by decide +kernel) c4541tll_closed c4541tlr_closed
theorem c4541trl_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541trl.values = true := by
  decide +kernel
theorem c4541trr_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541trr.values = true := by
  decide +kernel
theorem c4541tr_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24428079822) c4541trl c4541trr (by decide +kernel) c4541trl_closed c4541trr_closed
theorem c4541t_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433771034809) c4541tl c4541tr (by decide +kernel) c4541tl_closed c4541tr_closed
noncomputable def c4541 : VerifiedNonhalting4 := ⟨c4541M,
  GhostNGram.check_neverHalts c4541M c4541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4541t_closed)⟩
noncomputable def c4542M : Machine 4 := unpackMachine4 1142308477
noncomputable def c4542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdc0c8fcc03c43f13030f0c00c0cf03fc0ccc
noncomputable def c4542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe03cccf3c0fb33ecccb0f2cfcb0fe
noncomputable def c4542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4542tl c4542tr
noncomputable def c4542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4542t⟩
theorem c4542tl_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542tl.values = true := by
  decide +kernel
theorem c4542tr_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542tr.values = true := by
  decide +kernel
theorem c4542t_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4542tl c4542tr (by decide +kernel) c4542tl_closed c4542tr_closed
noncomputable def c4542 : VerifiedNonhalting4 := ⟨c4542M,
  GhostNGram.check_neverHalts c4542M c4542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4542t_closed)⟩
noncomputable def c4543M : Machine 4 := unpackMachine4 1145508477
noncomputable def c4543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30f0c00c0c0cf033f0c
noncomputable def c4543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf334ff133c7cf10fc7ff1
noncomputable def c4543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4543tll c4543tlr
noncomputable def c4543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ecfcb03e0cfb332ff370320ccb0f2
noncomputable def c4543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfb0fecff8cf3
noncomputable def c4543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4543trl c4543trr
noncomputable def c4543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4543tl c4543tr
noncomputable def c4543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4543t⟩
theorem c4543tll_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543tll.values = true := by
  decide +kernel
theorem c4543tlr_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543tlr.values = true := by
  decide +kernel
theorem c4543tl_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4543tll c4543tlr (by decide +kernel) c4543tll_closed c4543tlr_closed
theorem c4543trl_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543trl.values = true := by
  decide +kernel
theorem c4543trr_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543trr.values = true := by
  decide +kernel
theorem c4543tr_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4543trl c4543trr (by decide +kernel) c4543trl_closed c4543trr_closed
theorem c4543t_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4543tl c4543tr (by decide +kernel) c4543tl_closed c4543tr_closed
noncomputable def c4543 : VerifiedNonhalting4 := ⟨c4543M,
  GhostNGram.check_neverHalts c4543M c4543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4543t_closed)⟩
noncomputable def c4544M : Machine 4 := unpackMachine4 1151908477
noncomputable def c4544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83f10f370323330fcc00c0c0c3c300f1
noncomputable def c4544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff80f333cf33ec3cb3f2c0fb0fe
noncomputable def c4544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4544tl c4544tr
noncomputable def c4544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4544t⟩
theorem c4544tl_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544tl.values = true := by
  decide +kernel
theorem c4544tr_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544tr.values = true := by
  decide +kernel
theorem c4544t_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4544tl c4544tr (by decide +kernel) c4544tl_closed c4544tr_closed
noncomputable def c4544 : VerifiedNonhalting4 := ⟨c4544M,
  GhostNGram.check_neverHalts c4544M c4544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4544t_closed)⟩
noncomputable def c4545M : Machine 4 := unpackMachine4 1091116477
noncomputable def c4545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c3cb3f20ccc3cdc0c8f0c00c0c0c03c7332
noncomputable def c4545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4545t⟩
theorem c4545t_closed : every (GhostNGram.checkLocal c4545M c4545S 1) c4545t.values = true := by
  decide +kernel
noncomputable def c4545 : VerifiedNonhalting4 := ⟨c4545M,
  GhostNGram.check_neverHalts c4545M c4545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4545t_closed)⟩
noncomputable def c4546M : Machine 4 := unpackMachine4 1103932477
noncomputable def c4546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333cf3fdc0cb00e03c70f100c0c0c33303fd
noncomputable def c4546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4546t⟩
theorem c4546t_closed : every (GhostNGram.checkLocal c4546M c4546S 1) c4546t.values = true := by
  decide +kernel
noncomputable def c4546 : VerifiedNonhalting4 := ⟨c4546M,
  GhostNGram.check_neverHalts c4546M c4546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4546t_closed)⟩
noncomputable def c4547M : Machine 4 := unpackMachine4 1135932477
noncomputable def c4547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cf0320ff73fdc0fb0f103f4ccc00c0c0c03c70fd
noncomputable def c4547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4547t⟩
theorem c4547t_closed : every (GhostNGram.checkLocal c4547M c4547S 1) c4547t.values = true := by
  decide +kernel
noncomputable def c4547 : VerifiedNonhalting4 := ⟨c4547M,
  GhostNGram.check_neverHalts c4547M c4547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4547t_closed)⟩
noncomputable def c4548M : Machine 4 := unpackMachine4 1091140477
noncomputable def c4548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fff43fd3ff703233f40f1f0f4c0c00c3c30f0c7cfd
noncomputable def c4548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4548t⟩
theorem c4548t_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548t.values = true := by
  decide +kernel
noncomputable def c4548 : VerifiedNonhalting4 := ⟨c4548M,
  GhostNGram.check_neverHalts c4548M c4548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4548t_closed)⟩
noncomputable def c4549M : Machine 4 := unpackMachine4 3651156477
noncomputable def c4549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3303f0320ff73fd30cc0fdc3c703dc0c403030c0c0c03c70fd
noncomputable def c4549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4549t⟩
theorem c4549t_closed : every (GhostNGram.checkLocal c4549M c4549S 1) c4549t.values = true := by
  decide +kernel
noncomputable def c4549 : VerifiedNonhalting4 := ⟨c4549M,
  GhostNGram.check_neverHalts c4549M c4549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4549t_closed)⟩
noncomputable def c4550M : Machine 4 := unpackMachine4 6211156477
noncomputable def c4550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333f03200cccf3c3c43fd00c0c0c03c73fd
noncomputable def c4550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4550t⟩
theorem c4550t_closed : every (GhostNGram.checkLocal c4550M c4550S 1) c4550t.values = true := by
  decide +kernel
noncomputable def c4550 : VerifiedNonhalting4 := ⟨c4550M,
  GhostNGram.check_neverHalts c4550M c4550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4550t_closed)⟩
noncomputable def c4551M : Machine 4 := unpackMachine4 10051156477
noncomputable def c4551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03233cc33d00c0c0c03c43fd
noncomputable def c4551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4551t⟩
theorem c4551t_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551t.values = true := by
  decide +kernel
noncomputable def c4551 : VerifiedNonhalting4 := ⟨c4551M,
  GhostNGram.check_neverHalts c4551M c4551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4551t_closed)⟩
noncomputable def c4552M : Machine 4 := unpackMachine4 12611156477
noncomputable def c4552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf33cf3f200ccff3ccc83fdc0c8f0c00c0c0c03c70f2
noncomputable def c4552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4552t⟩
theorem c4552t_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552t.values = true := by
  decide +kernel
noncomputable def c4552 : VerifiedNonhalting4 := ⟨c4552M,
  GhostNGram.check_neverHalts c4552M c4552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4552t_closed)⟩
noncomputable def c4553M : Machine 4 := unpackMachine4 15171156477
noncomputable def c4553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc0c8cf3f3cc3fd3ff7c0c00c0c0c03c7ffd
noncomputable def c4553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4553t⟩
theorem c4553t_closed : every (GhostNGram.checkLocal c4553M c4553S 1) c4553t.values = true := by
  decide +kernel
noncomputable def c4553 : VerifiedNonhalting4 := ⟨c4553M,
  GhostNGram.check_neverHalts c4553M c4553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4553t_closed)⟩
noncomputable def c4554M : Machine 4 := unpackMachine4 16451156477
noncomputable def c4554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c3100c3c3030300f1
noncomputable def c4554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fccf3fff7032f0cfcf3
noncomputable def c4554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4554tl c4554tr
noncomputable def c4554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4554t⟩
theorem c4554tl_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554tl.values = true := by
  decide +kernel
theorem c4554tr_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554tr.values = true := by
  decide +kernel
theorem c4554t_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4554tl c4554tr (by decide +kernel) c4554tl_closed c4554tr_closed
noncomputable def c4554 : VerifiedNonhalting4 := ⟨c4554M,
  GhostNGram.check_neverHalts c4554M c4554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4554t_closed)⟩
noncomputable def c4555M : Machine 4 := unpackMachine4 19011156477
noncomputable def c4555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff33cf032f0cfcf33ff7cfd0ff40f100c0c0c33f7ffd
noncomputable def c4555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4555t⟩
theorem c4555t_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555t.values = true := by
  decide +kernel
noncomputable def c4555 : VerifiedNonhalting4 := ⟨c4555M,
  GhostNGram.check_neverHalts c4555M c4555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4555t_closed)⟩
noncomputable def c4556M : Machine 4 := unpackMachine4 22851156477
noncomputable def c4556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcffc0c8cf303c403030303fd
noncomputable def c4556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4556t⟩
theorem c4556t_closed : every (GhostNGram.checkLocal c4556M c4556S 1) c4556t.values = true := by
  decide +kernel
noncomputable def c4556 : VerifiedNonhalting4 := ⟨c4556M,
  GhostNGram.check_neverHalts c4556M c4556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4556t_closed)⟩
noncomputable def c4557M : Machine 4 := unpackMachine4 1097588477
noncomputable def c4557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdc03f403fdc0ff400f103fc433cc000c0300c0ff33003d
noncomputable def c4557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcccfce0c3cc33f333fc8c0ce303c8c3f203fc8c3ce
noncomputable def c4557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4557tl c4557tr
noncomputable def c4557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4557t⟩
theorem c4557tl_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tl.values = true := by
  decide +kernel
theorem c4557tr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tr.values = true := by
  decide +kernel
theorem c4557t_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4557tl c4557tr (by decide +kernel) c4557tl_closed c4557tr_closed
noncomputable def c4557 : VerifiedNonhalting4 := ⟨c4557M,
  GhostNGram.check_neverHalts c4557M c4557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4557t_closed)⟩
noncomputable def c4558M : Machine 4 := unpackMachine4 1100788477
noncomputable def c4558tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a92b80f96e9d52403e6fc6ed680f96e9000003be255ad680f96e995da03e5ba4000000328195da001f59292b8007d646b5a001f5900000000180000a0001430002be27d24bb5a001f59000044e9281
noncomputable def c4558tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa4b8001f34eedd0007cd395f4001f34c00280077ab2ea803be5180003e274836b74001f34c05d1df1a1e95f4000287a92e0000a1e6b74000287afaa000038297280000e080001df1382bb74000287b5490007e3e
noncomputable def c4558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1901059900290) c4558tl c4558tr
noncomputable def c4558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df101def89c0038000), (unpackWindows 13 3 5 0x525c95f576e9add00baa4ae5d535494aedbb5ad6b40028000), c4558t⟩
theorem c4558tl_closed : every (GhostNGram.checkLocal c4558M c4558S 2) c4558tl.values = true := by
  decide +kernel
theorem c4558tr_closed : every (GhostNGram.checkLocal c4558M c4558S 2) c4558tr.values = true := by
  decide +kernel
theorem c4558t_closed : every (GhostNGram.checkLocal c4558M c4558S 2) c4558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1901059900290) c4558tl c4558tr (by decide +kernel) c4558tl_closed c4558tr_closed
noncomputable def c4558 : VerifiedNonhalting4 := ⟨c4558M,
  GhostNGram.check_neverHalts c4558M c4558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4558t_closed)⟩
noncomputable def c4559M : Machine 4 := unpackMachine4 1110388477
noncomputable def c4559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4fcc03c43f13030f0c00c0c303cc0ccc
noncomputable def c4559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcf0cecf38cf3cfcb00ecccb0f20fcb30e
noncomputable def c4559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4559tl c4559tr
noncomputable def c4559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4559t⟩
theorem c4559tl_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559tl.values = true := by
  decide +kernel
theorem c4559tr_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559tr.values = true := by
  decide +kernel
theorem c4559t_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4559tl c4559tr (by decide +kernel) c4559tl_closed c4559tr_closed
noncomputable def c4559 : VerifiedNonhalting4 := ⟨c4559M,
  GhostNGram.check_neverHalts c4559M c4559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4559t_closed)⟩
noncomputable def c4560M : Machine 4 := unpackMachine4 1113588477
noncomputable def c4560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f313330fcc30c4ff0ffc0cf000c3c30f3c0c0c
noncomputable def c4560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f3c3383cecf3b0320fc83fd0fc4cfd3ff700e
noncomputable def c4560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4560tl c4560tr
noncomputable def c4560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4560t⟩
theorem c4560tl_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560tl.values = true := by
  decide +kernel
theorem c4560tr_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560tr.values = true := by
  decide +kernel
theorem c4560t_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4560tl c4560tr (by decide +kernel) c4560tl_closed c4560tr_closed
noncomputable def c4560 : VerifiedNonhalting4 := ⟨c4560M,
  GhostNGram.check_neverHalts c4560M c4560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4560t_closed)⟩
noncomputable def c4561M : Machine 4 := unpackMachine4 1119988477
noncomputable def c4561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc83f103f43fd3330fcc00c0c0c3c300f1
noncomputable def c4561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fccc333ccccf3cc3b0ce0fcb3f2c03b3ce
noncomputable def c4561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4561tl c4561tr
noncomputable def c4561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4561t⟩
theorem c4561tl_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561tl.values = true := by
  decide +kernel
theorem c4561tr_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561tr.values = true := by
  decide +kernel
theorem c4561t_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4561tl c4561tr (by decide +kernel) c4561tl_closed c4561tr_closed
noncomputable def c4561 : VerifiedNonhalting4 := ⟨c4561M,
  GhostNGram.check_neverHalts c4561M c4561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4561t_closed)⟩
noncomputable def c4562M : Machine 4 := unpackMachine4 1129588477
noncomputable def c4562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd03fc7303dcc3f43fcc000c0300c0cf3000f1
noncomputable def c4562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcccffe0c3ccc0fecfff4c03203fc8c3fe
noncomputable def c4562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c4562tl c4562tr
noncomputable def c4562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4562t⟩
theorem c4562tl_closed : every (GhostNGram.checkLocal c4562M c4562S 2) c4562tl.values = true := by
  decide +kernel
theorem c4562tr_closed : every (GhostNGram.checkLocal c4562M c4562S 2) c4562tr.values = true := by
  decide +kernel
theorem c4562t_closed : every (GhostNGram.checkLocal c4562M c4562S 2) c4562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c4562tl c4562tr (by decide +kernel) c4562tl_closed c4562tr_closed
noncomputable def c4562 : VerifiedNonhalting4 := ⟨c4562M,
  GhostNGram.check_neverHalts c4562M c4562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4562t_closed)⟩
noncomputable def c4563M : Machine 4 := unpackMachine4 1142388477
noncomputable def c4563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3fe33cf03ec0c83f2c3f83f13f300f1303003033c0ff033303fd
noncomputable def c4563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4563t⟩
theorem c4563t_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563t.values = true := by
  decide +kernel
noncomputable def c4563 : VerifiedNonhalting4 := ⟨c4563M,
  GhostNGram.check_neverHalts c4563M c4563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4563t_closed)⟩
noncomputable def c4564M : Machine 4 := unpackMachine4 1145588477
noncomputable def c4564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf30fcfffecff8ffe33cf03ec3fb0323ff7ffd0fc83fe
noncomputable def c4564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4564tl c4564tr
noncomputable def c4564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4564t⟩
theorem c4564tl_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564tl.values = true := by
  decide +kernel
theorem c4564tr_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564tr.values = true := by
  decide +kernel
theorem c4564t_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4564tl c4564tr (by decide +kernel) c4564tl_closed c4564tr_closed
noncomputable def c4564 : VerifiedNonhalting4 := ⟨c4564M,
  GhostNGram.check_neverHalts c4564M c4564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4564t_closed)⟩
noncomputable def c4565M : Machine 4 := unpackMachine4 1151988477
noncomputable def c4565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f3c3f83f2c0fb3fe0ff40f10fc4ccc00c0c0c3f33032
noncomputable def c4565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4565t⟩
theorem c4565t_closed : every (GhostNGram.checkLocal c4565M c4565S 1) c4565t.values = true := by
  decide +kernel
noncomputable def c4565 : VerifiedNonhalting4 := ⟨c4565M,
  GhostNGram.check_neverHalts c4565M c4565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4565t_closed)⟩
noncomputable def c4566M : Machine 4 := unpackMachine4 1094396477
noncomputable def c4566tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2da0f6becd216a9dafb34adaa76becd2b681dafb342da076becd21681dafb342daa76becd21680007b34000af6bec90b680007b3485aa0001430000000018085a40000600002800050c000a76bec92b680007b34
noncomputable def c4566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d5b00ed7d5016c03b5f56d0b00ed7d5b56cd7b6b0405b35edac1b42cd7b6b06d0b0003ac9000003b5e5400000032810000d7a4a0616abdafb34ada0f6becd0b6abdafb34adaaf6becd000035ed795
noncomputable def c4566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295724702516) c4566tll c4566tlr
noncomputable def c4566trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb6a80076ab0000f6bd20c00280076abb56cd7b60f805b35ed83eb42cd7b60f80001daf483b42c03b60fad0b000091e016c03b60f80550000382b42cd7b5f56d5b35ed7d5b5540000e0ad5b00ed83e
noncomputable def c4566trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b6abdaf6db2daaf6bdb6e16abdaf6db85a0f6bdb6c002bdaf6db2da0f6bdb6eb683daf6db85aa76bdb6eb681daf6db2daa76bdb6cb681daf6dbadaa001daac0029daf6db85a076bdb6eb6a9daf6db
noncomputable def c4566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296331138731) c4566trl c4566trr
noncomputable def c4566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24484173781) c4566tl c4566tr
noncomputable def c4566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed79daf6bda03b40038000), (unpackWindows 11 3 5 0x16adad0b00b6adab0b54b6ad6d085a05b400028000), c4566t⟩
theorem c4566tll_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566tll.values = true := by
  decide +kernel
theorem c4566tlr_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566tlr.values = true := by
  decide +kernel
theorem c4566tl_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295724702516) c4566tll c4566tlr (by decide +kernel) c4566tll_closed c4566tlr_closed
theorem c4566trl_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566trl.values = true := by
  decide +kernel
theorem c4566trr_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566trr.values = true := by
  decide +kernel
theorem c4566tr_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296331138731) c4566trl c4566trr (by decide +kernel) c4566trl_closed c4566trr_closed
theorem c4566t_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24484173781) c4566tl c4566tr (by decide +kernel) c4566tl_closed c4566tr_closed
noncomputable def c4566 : VerifiedNonhalting4 := ⟨c4566M,
  GhostNGram.check_neverHalts c4566M c4566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4566t_closed)⟩
noncomputable def c4567M : Machine 4 := unpackMachine4 1097596477
noncomputable def c4567tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef78017d64015e03f7590af78073d647bde01cf590af78017d64000a78cf490af7800dd64000000006035428000180000a0001431ef7800dd64
noncomputable def c4567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bde06e5fa4baa0007ec5015e06e5fa4af781b97e97ea8000e65400000f19950000000ca0400046692817ea80001a35faa0000b9d
noncomputable def c4567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2175937806977) c4567tll c4567tlr
noncomputable def c4567trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17403c693805500003827bf400028d9efd0003a4e2bde0be5fa5ef782f97e92bde39e5fa5ef78e797e9015e0be5fa40029fb97e9
noncomputable def c4567trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17403f734defd0073cd32bf4005f34defd0017cd32bf4003734defd000dcd32bf4001e9d80001e33483000a001e2acafd0073cd3
noncomputable def c4567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2129498475102) c4567trl c4567trr
noncomputable def c4567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23503280105) c4567tl c4567tr
noncomputable def c4567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xfd002e78cc03980f1001a001c0018000), (unpackWindows 9 3 5 0x3dfa2bf402e9faa3def2bde02bc0028000), c4567t⟩
theorem c4567tll_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567tll.values = true := by
  decide +kernel
theorem c4567tlr_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567tlr.values = true := by
  decide +kernel
theorem c4567tl_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2175937806977) c4567tll c4567tlr (by decide +kernel) c4567tll_closed c4567tlr_closed
theorem c4567trl_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567trl.values = true := by
  decide +kernel
theorem c4567trr_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567trr.values = true := by
  decide +kernel
theorem c4567tr_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2129498475102) c4567trl c4567trr (by decide +kernel) c4567trl_closed c4567trr_closed
theorem c4567t_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23503280105) c4567tl c4567tr (by decide +kernel) c4567tl_closed c4567tr_closed
noncomputable def c4567 : VerifiedNonhalting4 := ⟨c4567M,
  GhostNGram.check_neverHalts c4567M c4567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4567t_closed)⟩
noncomputable def c4568M : Machine 4 := unpackMachine4 1100796477
noncomputable def c4568tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xba900f9bf195da03e5ba752b80f96e96b5a03e5ba40003e29281000003be256ed680f96e9d4ae001f592ed68007d6495da001f5900029df1d2400000000600002800050c6b5a001f5900000003281
noncomputable def c4568tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x352e0007cd3bb74001f34e57d0007cd3000a001deac05d00ef946000077c520dadd0007cd3d4b8000287aedd0000a1e95f4000287a5ca00003826ea80000e0afaa00003826b740002878ba90007e3e
noncomputable def c4568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c4568tl c4568tr
noncomputable def c4568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3be203bc0038000), (unpackWindows 12 3 5 0xd4b92beaedd35ba0175a95cba94aedbb5ad6b40028000), c4568t⟩
theorem c4568tl_closed : every (GhostNGram.checkLocal c4568M c4568S 2) c4568tl.values = true := by
  decide +kernel
theorem c4568tr_closed : every (GhostNGram.checkLocal c4568M c4568S 2) c4568tr.values = true := by
  decide +kernel
theorem c4568t_closed : every (GhostNGram.checkLocal c4568M c4568S 2) c4568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c4568tl c4568tr (by decide +kernel) c4568tl_closed c4568tr_closed
noncomputable def c4568 : VerifiedNonhalting4 := ⟨c4568M,
  GhostNGram.check_neverHalts c4568M c4568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4568t_closed)⟩
noncomputable def c4569M : Machine 4 := unpackMachine4 1110396477
noncomputable def c4569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4fcc03c43f13030f0c00c0c303cc0ccc
noncomputable def c4569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3ce33cc3f3c03b30ecccb0f2cfcb0ce
noncomputable def c4569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4569tl c4569tr
noncomputable def c4569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4569t⟩
theorem c4569tl_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569tl.values = true := by
  decide +kernel
theorem c4569tr_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569tr.values = true := by
  decide +kernel
theorem c4569t_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4569tl c4569tr (by decide +kernel) c4569tl_closed c4569tr_closed
noncomputable def c4569 : VerifiedNonhalting4 := ⟨c4569M,
  GhostNGram.check_neverHalts c4569M c4569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4569t_closed)⟩
noncomputable def c4570M : Machine 4 := unpackMachine4 1119996477
noncomputable def c4570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc83f103f43fd3330fcc00c0c0c3c300f1
noncomputable def c4570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccf3333cc3f3c33b3cecfcb00ecc38c33
noncomputable def c4570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4570tl c4570tr
noncomputable def c4570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4570t⟩
theorem c4570tl_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tl.values = true := by
  decide +kernel
theorem c4570tr_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tr.values = true := by
  decide +kernel
theorem c4570t_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4570tl c4570tr (by decide +kernel) c4570tl_closed c4570tr_closed
noncomputable def c4570 : VerifiedNonhalting4 := ⟨c4570M,
  GhostNGram.check_neverHalts c4570M c4570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4570t_closed)⟩
noncomputable def c4571M : Machine 4 := unpackMachine4 1126396477
noncomputable def c4571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd03fc73fcc003c4c0fdccf3330cc0cf30300c000c33030cc0303fcc
noncomputable def c4571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f3cc3cc33f303fccc3fe33ff8c03e33ff4c032303f830f3
noncomputable def c4571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4571tl c4571tr
noncomputable def c4571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c4571t⟩
theorem c4571tl_closed : every (GhostNGram.checkLocal c4571M c4571S 2) c4571tl.values = true := by
  decide +kernel
theorem c4571tr_closed : every (GhostNGram.checkLocal c4571M c4571S 2) c4571tr.values = true := by
  decide +kernel
theorem c4571t_closed : every (GhostNGram.checkLocal c4571M c4571S 2) c4571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4571tl c4571tr (by decide +kernel) c4571tl_closed c4571tr_closed
noncomputable def c4571 : VerifiedNonhalting4 := ⟨c4571M,
  GhostNGram.check_neverHalts c4571M c4571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4571t_closed)⟩
noncomputable def c4572M : Machine 4 := unpackMachine4 1142396477
noncomputable def c4572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cff8cf3c0f83fdc0cb0fe03c4ccc3f30ff000c0cf030303f1
noncomputable def c4572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4572t⟩
theorem c4572t_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572t.values = true := by
  decide +kernel
noncomputable def c4572 : VerifiedNonhalting4 := ⟨c4572M,
  GhostNGram.check_neverHalts c4572M c4572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4572t_closed)⟩
noncomputable def c4573M : Machine 4 := unpackMachine4 1151996477
noncomputable def c4573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff3cffb03ec3f8cf30ff40f10fc4ccc00c0c0c3f33032
noncomputable def c4573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4573t⟩
theorem c4573t_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573t.values = true := by
  decide +kernel
noncomputable def c4573 : VerifiedNonhalting4 := ⟨c4573M,
  GhostNGram.check_neverHalts c4573M c4573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4573t_closed)⟩
noncomputable def c4574M : Machine 4 := unpackMachine4 1158244477
noncomputable def c4574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc00e0f380f100c0c0c0333032
noncomputable def c4574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4574t⟩
theorem c4574t_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574t.values = true := by
  decide +kernel
noncomputable def c4574 : VerifiedNonhalting4 := ⟨c4574M,
  GhostNGram.check_neverHalts c4574M c4574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4574t_closed)⟩
noncomputable def c4575M : Machine 4 := unpackMachine4 1161452477
noncomputable def c4575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c400d30300cc00c0c3000303cc
noncomputable def c4575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f380f333cc00e00cb0320fc80ce
noncomputable def c4575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4575tl c4575tr
noncomputable def c4575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4575t⟩
theorem c4575tl_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575tl.values = true := by
  decide +kernel
theorem c4575tr_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575tr.values = true := by
  decide +kernel
theorem c4575t_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4575tl c4575tr (by decide +kernel) c4575tl_closed c4575tr_closed
noncomputable def c4575 : VerifiedNonhalting4 := ⟨c4575M,
  GhostNGram.check_neverHalts c4575M c4575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4575t_closed)⟩
noncomputable def c4576M : Machine 4 := unpackMachine4 1161460477
noncomputable def c4576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0cdc0c83ce00c40f100c0c30303000d
noncomputable def c4576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4576t⟩
theorem c4576t_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576t.values = true := by
  decide +kernel
noncomputable def c4576 : VerifiedNonhalting4 := ⟨c4576M,
  GhostNGram.check_neverHalts c4576M c4576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4576t_closed)⟩
noncomputable def c4577M : Machine 4 := unpackMachine4 1161468477
noncomputable def c4577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf03200383ce00c40f100c0c3030300cd
noncomputable def c4577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4577t⟩
theorem c4577t_closed : every (GhostNGram.checkLocal c4577M c4577S 1) c4577t.values = true := by
  decide +kernel
noncomputable def c4577 : VerifiedNonhalting4 := ⟨c4577M,
  GhostNGram.check_neverHalts c4577M c4577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4577t_closed)⟩
noncomputable def c4578M : Machine 4 := unpackMachine4 1161492477
noncomputable def c4578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3cfcb332c3c83ce0f340f10334c0c00c03303c33032
noncomputable def c4578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4578t⟩
theorem c4578t_closed : every (GhostNGram.checkLocal c4578M c4578S 1) c4578t.values = true := by
  decide +kernel
noncomputable def c4578 : VerifiedNonhalting4 := ⟨c4578M,
  GhostNGram.check_neverHalts c4578M c4578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4578t_closed)⟩
noncomputable def c4579M : Machine 4 := unpackMachine4 1161500477
noncomputable def c4579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33cc0cd0f37032303033100c0cf03fc00f1
noncomputable def c4579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4579t⟩
theorem c4579t_closed : every (GhostNGram.checkLocal c4579M c4579S 1) c4579t.values = true := by
  decide +kernel
noncomputable def c4579 : VerifiedNonhalting4 := ⟨c4579M,
  GhostNGram.check_neverHalts c4579M c4579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4579t_closed)⟩
noncomputable def c4580M : Machine 4 := unpackMachine4 1161508477
noncomputable def c4580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83cdc0c80f100c0c0c3c300cd
noncomputable def c4580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cec3c83f2cfc80f3
noncomputable def c4580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4580tl c4580tr
noncomputable def c4580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4580t⟩
theorem c4580tl_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580tl.values = true := by
  decide +kernel
theorem c4580tr_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580tr.values = true := by
  decide +kernel
theorem c4580t_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4580tl c4580tr (by decide +kernel) c4580tl_closed c4580tr_closed
noncomputable def c4580 : VerifiedNonhalting4 := ⟨c4580M,
  GhostNGram.check_neverHalts c4580M c4580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4580t_closed)⟩
noncomputable def c4581M : Machine 4 := unpackMachine4 1161516477
noncomputable def c4581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc83cdc0c80f100c0c0c3c300cd
noncomputable def c4581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cec3c83f2cfc8333
noncomputable def c4581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4581tl c4581tr
noncomputable def c4581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4581t⟩
theorem c4581tl_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581tl.values = true := by
  decide +kernel
theorem c4581tr_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581tr.values = true := by
  decide +kernel
theorem c4581t_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4581tl c4581tr (by decide +kernel) c4581tl_closed c4581tr_closed
noncomputable def c4581 : VerifiedNonhalting4 := ⟨c4581M,
  GhostNGram.check_neverHalts c4581M c4581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4581t_closed)⟩
noncomputable def c4582M : Machine 4 := unpackMachine4 1161532477
noncomputable def c4582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c83ce03c403030300fd
noncomputable def c4582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4582t⟩
theorem c4582t_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582t.values = true := by
  decide +kernel
noncomputable def c4582 : VerifiedNonhalting4 := ⟨c4582M,
  GhostNGram.check_neverHalts c4582M c4582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4582t_closed)⟩
noncomputable def c4583M : Machine 4 := unpackMachine4 1161540477
noncomputable def c4583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c3c3030300f1
noncomputable def c4583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bfce33cc3ce33f7cfdc0cb3ce
noncomputable def c4583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4583tl c4583tr
noncomputable def c4583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4583t⟩
theorem c4583tl_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583tl.values = true := by
  decide +kernel
theorem c4583tr_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583tr.values = true := by
  decide +kernel
theorem c4583t_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4583tl c4583tr (by decide +kernel) c4583tl_closed c4583tr_closed
noncomputable def c4583 : VerifiedNonhalting4 := ⟨c4583M,
  GhostNGram.check_neverHalts c4583M c4583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4583t_closed)⟩
noncomputable def c4584M : Machine 4 := unpackMachine4 1161548477
noncomputable def c4584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce33ccc0ec3f70320f380f1c3c4c0c00c0c30c0c40fd
noncomputable def c4584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4584t⟩
theorem c4584t_closed : every (GhostNGram.checkLocal c4584M c4584S 1) c4584t.values = true := by
  decide +kernel
noncomputable def c4584 : VerifiedNonhalting4 := ⟨c4584M,
  GhostNGram.check_neverHalts c4584M c4584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4584t_closed)⟩
noncomputable def c4585M : Machine 4 := unpackMachine4 1161572477
noncomputable def c4585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c4585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4fccf3303cccf33fcc
noncomputable def c4585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4585tll c4585tlr
noncomputable def c4585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fd3fc7ff100f70fd
noncomputable def c4585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bfce33cc3cec0380cec33b3ce
noncomputable def c4585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4585trl c4585trr
noncomputable def c4585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4585tl c4585tr
noncomputable def c4585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4585t⟩
theorem c4585tll_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tll.values = true := by
  decide +kernel
theorem c4585tlr_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tlr.values = true := by
  decide +kernel
theorem c4585tl_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4585tll c4585tlr (by decide +kernel) c4585tll_closed c4585tlr_closed
theorem c4585trl_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585trl.values = true := by
  decide +kernel
theorem c4585trr_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585trr.values = true := by
  decide +kernel
theorem c4585tr_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4585trl c4585trr (by decide +kernel) c4585trl_closed c4585trr_closed
theorem c4585t_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4585tl c4585tr (by decide +kernel) c4585tl_closed c4585tr_closed
noncomputable def c4585 : VerifiedNonhalting4 := ⟨c4585M,
  GhostNGram.check_neverHalts c4585M c4585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4585t_closed)⟩
noncomputable def c4586M : Machine 4 := unpackMachine4 1161580477
noncomputable def c4586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f13333ccc00c0c303030031
noncomputable def c4586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfceff38cf3c0383ce03f70fdc0cb3ce
noncomputable def c4586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4586tl c4586tr
noncomputable def c4586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4586t⟩
theorem c4586tl_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586tl.values = true := by
  decide +kernel
theorem c4586tr_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586tr.values = true := by
  decide +kernel
theorem c4586t_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4586tl c4586tr (by decide +kernel) c4586tl_closed c4586tr_closed
noncomputable def c4586 : VerifiedNonhalting4 := ⟨c4586M,
  GhostNGram.check_neverHalts c4586M c4586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4586t_closed)⟩
noncomputable def c4587M : Machine 4 := unpackMachine4 1161588477
noncomputable def c4587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20f38cf303f43fd00c0c0c03c7032
noncomputable def c4587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4587t⟩
theorem c4587t_closed : every (GhostNGram.checkLocal c4587M c4587S 1) c4587t.values = true := by
  decide +kernel
noncomputable def c4587 : VerifiedNonhalting4 := ⟨c4587M,
  GhostNGram.check_neverHalts c4587M c4587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4587t_closed)⟩
noncomputable def c4588M : Machine 4 := unpackMachine4 1161596477
noncomputable def c4588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20f38cf303f43fd00c0c0c03c7032
noncomputable def c4588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4588t⟩
theorem c4588t_closed : every (GhostNGram.checkLocal c4588M c4588S 1) c4588t.values = true := by
  decide +kernel
noncomputable def c4588 : VerifiedNonhalting4 := ⟨c4588M,
  GhostNGram.check_neverHalts c4588M c4588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4588t_closed)⟩
noncomputable def c4589M : Machine 4 := unpackMachine4 1164644477
noncomputable def c4589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f303383ce03cf0320fc80f100c0c0c00c800e
noncomputable def c4589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4589t⟩
theorem c4589t_closed : every (GhostNGram.checkLocal c4589M c4589S 1) c4589t.values = true := by
  decide +kernel
noncomputable def c4589 : VerifiedNonhalting4 := ⟨c4589M,
  GhostNGram.check_neverHalts c4589M c4589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4589t_closed)⟩
noncomputable def c4590M : Machine 4 := unpackMachine4 8847844477
noncomputable def c4590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cf3f20f38ff3ccc80f1c0c8c0c00c03303c330f2
noncomputable def c4590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4590t⟩
theorem c4590t_closed : every (GhostNGram.checkLocal c4590M c4590S 1) c4590t.values = true := by
  decide +kernel
noncomputable def c4590 : VerifiedNonhalting4 := ⟨c4590M,
  GhostNGram.check_neverHalts c4590M c4590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4590t_closed)⟩
noncomputable def c4591M : Machine 4 := unpackMachine4 15247844477
noncomputable def c4591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f38cf303c40303033032
noncomputable def c4591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4591t⟩
theorem c4591t_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591t.values = true := by
  decide +kernel
noncomputable def c4591 : VerifiedNonhalting4 := ⟨c4591M,
  GhostNGram.check_neverHalts c4591M c4591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4591t_closed)⟩
noncomputable def c4592M : Machine 4 := unpackMachine4 22927844477
noncomputable def c4592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f233fc4c03230fc4c0f100fc40ff1ccf3330cc0cf33300c000c0300c0c33000f1
noncomputable def c4592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303ffc03fc03ffc00fc33f3ccfcc00ff0c3cccfcec00ccc3ce3033803ce03f3b30f3
noncomputable def c4592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c4592tl c4592tr
noncomputable def c4592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c4592t⟩
theorem c4592tl_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592tl.values = true := by
  decide +kernel
theorem c4592tr_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592tr.values = true := by
  decide +kernel
theorem c4592t_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c4592tl c4592tr (by decide +kernel) c4592tl_closed c4592tr_closed
noncomputable def c4592 : VerifiedNonhalting4 := ⟨c4592M,
  GhostNGram.check_neverHalts c4592M c4592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4592t_closed)⟩
noncomputable def c4593M : Machine 4 := unpackMachine4 1174244477
noncomputable def c4593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c3cb3f20f380f1c0c8c0c00c03303c33332
noncomputable def c4593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4593t⟩
theorem c4593t_closed : every (GhostNGram.checkLocal c4593M c4593S 1) c4593t.values = true := by
  decide +kernel
noncomputable def c4593 : VerifiedNonhalting4 := ⟨c4593M,
  GhostNGram.check_neverHalts c4593M c4593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4593t_closed)⟩
noncomputable def c4594M : Machine 4 := unpackMachine4 1177452477
noncomputable def c4594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c40cc0f300313fc000c00c0c3033c0c0c
noncomputable def c4594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ce03cccf30fc800e0f34032c0c80ce
noncomputable def c4594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4594tl c4594tr
noncomputable def c4594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4594t⟩
theorem c4594tl_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594tl.values = true := by
  decide +kernel
theorem c4594tr_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594tr.values = true := by
  decide +kernel
theorem c4594t_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4594tl c4594tr (by decide +kernel) c4594tl_closed c4594tr_closed
noncomputable def c4594 : VerifiedNonhalting4 := ⟨c4594M,
  GhostNGram.check_neverHalts c4594M c4594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4594t_closed)⟩
noncomputable def c4595M : Machine 4 := unpackMachine4 1177460477
noncomputable def c4595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38cf30f3400d03370320cc4c0c00c4cf000c0c303fc00f1
noncomputable def c4595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4595t⟩
theorem c4595t_closed : every (GhostNGram.checkLocal c4595M c4595S 1) c4595t.values = true := by
  decide +kernel
noncomputable def c4595 : VerifiedNonhalting4 := ⟨c4595M,
  GhostNGram.check_neverHalts c4595M c4595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4595t_closed)⟩
noncomputable def c4596M : Machine 4 := unpackMachine4 1177468477
noncomputable def c4596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33cc3cdc0c80ce303033100c0cf03fc00f1
noncomputable def c4596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4596t⟩
theorem c4596t_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596t.values = true := by
  decide +kernel
noncomputable def c4596 : VerifiedNonhalting4 := ⟨c4596M,
  GhostNGram.check_neverHalts c4596M c4596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4596t_closed)⟩
noncomputable def c4597M : Machine 4 := unpackMachine4 1177492477
noncomputable def c4597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3ce33cf0f2c0cb332cfc80f13c303313fc00300cc0cf030303cd
noncomputable def c4597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4597t⟩
theorem c4597t_closed : every (GhostNGram.checkLocal c4597M c4597S 1) c4597t.values = true := by
  decide +kernel
noncomputable def c4597 : VerifiedNonhalting4 := ⟨c4597M,
  GhostNGram.check_neverHalts c4597M c4597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4597t_closed)⟩
noncomputable def c4598M : Machine 4 := unpackMachine4 1177500477
noncomputable def c4598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3cdc0c83ce303033100c0cf03fc00f1
noncomputable def c4598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4598t⟩
theorem c4598t_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598t.values = true := by
  decide +kernel
noncomputable def c4598 : VerifiedNonhalting4 := ⟨c4598M,
  GhostNGram.check_neverHalts c4598M c4598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4598t_closed)⟩
noncomputable def c4599M : Machine 4 := unpackMachine4 1177508477
noncomputable def c4599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c4599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcf3f2cccb0f20fc83ce
noncomputable def c4599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4599tl c4599tr
noncomputable def c4599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4599t⟩
theorem c4599tl_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599tl.values = true := by
  decide +kernel
theorem c4599tr_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599tr.values = true := by
  decide +kernel
theorem c4599t_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4599tl c4599tr (by decide +kernel) c4599tl_closed c4599tr_closed
noncomputable def c4599 : VerifiedNonhalting4 := ⟨c4599M,
  GhostNGram.check_neverHalts c4599M c4599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4599t_closed)⟩
noncomputable def c4600M : Machine 4 := unpackMachine4 1177516477
noncomputable def c4600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c4600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ccccf30fcf3f203cb0f20fc83ce
noncomputable def c4600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4600tl c4600tr
noncomputable def c4600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4600t⟩
theorem c4600tl_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tl.values = true := by
  decide +kernel
theorem c4600tr_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tr.values = true := by
  decide +kernel
theorem c4600t_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4600tl c4600tr (by decide +kernel) c4600tl_closed c4600tr_closed
noncomputable def c4600 : VerifiedNonhalting4 := ⟨c4600M,
  GhostNGram.check_neverHalts c4600M c4600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4600t_closed)⟩
noncomputable def c4601M : Machine 4 := unpackMachine4 1177532477
noncomputable def c4601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033ff03033cf000c3c3033c0ff0
noncomputable def c4601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4c31f330fccff33c31
noncomputable def c4601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4601tll c4601tlr
noncomputable def c4601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd0cf4f3dfcf7cfd
noncomputable def c4601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffce33cf3cec03b0ce0f38fce
noncomputable def c4601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4601trl c4601trr
noncomputable def c4601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4601tl c4601tr
noncomputable def c4601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4601t⟩
theorem c4601tll_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tll.values = true := by
  decide +kernel
theorem c4601tlr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tlr.values = true := by
  decide +kernel
theorem c4601tl_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4601tll c4601tlr (by decide +kernel) c4601tll_closed c4601tlr_closed
theorem c4601trl_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601trl.values = true := by
  decide +kernel
theorem c4601trr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601trr.values = true := by
  decide +kernel
theorem c4601tr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4601trl c4601trr (by decide +kernel) c4601trl_closed c4601trr_closed
theorem c4601t_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4601tl c4601tr (by decide +kernel) c4601tl_closed c4601tr_closed
noncomputable def c4601 : VerifiedNonhalting4 := ⟨c4601M,
  GhostNGram.check_neverHalts c4601M c4601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4601t_closed)⟩
noncomputable def c4602M : Machine 4 := unpackMachine4 1177540477
noncomputable def c4602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc0c0cf033cf000c3c3033c0ff0
noncomputable def c4602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c4f3130c7c310cc7f31
noncomputable def c4602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4602tll c4602tlr
noncomputable def c4602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c4602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffce33cf3cec03b0ce0f38fce
noncomputable def c4602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4602trl c4602trr
noncomputable def c4602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4602tl c4602tr
noncomputable def c4602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4602t⟩
theorem c4602tll_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tll.values = true := by
  decide +kernel
theorem c4602tlr_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tlr.values = true := by
  decide +kernel
theorem c4602tl_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4602tll c4602tlr (by decide +kernel) c4602tll_closed c4602tlr_closed
theorem c4602trl_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602trl.values = true := by
  decide +kernel
theorem c4602trr_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602trr.values = true := by
  decide +kernel
theorem c4602tr_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4602trl c4602trr (by decide +kernel) c4602trl_closed c4602trr_closed
theorem c4602t_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4602tl c4602tr (by decide +kernel) c4602tl_closed c4602tr_closed
noncomputable def c4602 : VerifiedNonhalting4 := ⟨c4602M,
  GhostNGram.check_neverHalts c4602M c4602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4602t_closed)⟩
noncomputable def c4603M : Machine 4 := unpackMachine4 1177572477
noncomputable def c4603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc43cc3030ccc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c4603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38cf3033b0ce0f38ffdc0c8cfd03c43f10ff700e
noncomputable def c4603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c4603tl c4603tr
noncomputable def c4603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4603t⟩
theorem c4603tl_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603tl.values = true := by
  decide +kernel
theorem c4603tr_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603tr.values = true := by
  decide +kernel
theorem c4603t_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c4603tl c4603tr (by decide +kernel) c4603tl_closed c4603tr_closed
noncomputable def c4603 : VerifiedNonhalting4 := ⟨c4603M,
  GhostNGram.check_neverHalts c4603M c4603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4603t_closed)⟩
noncomputable def c4604M : Machine 4 := unpackMachine4 1177580477
noncomputable def c4604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc4c0c3330fccf3c0ff000c3c3033c3ff0
noncomputable def c4604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce33cf00ec3383ce0ff4ffd03c43f133f7032
noncomputable def c4604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c4604tl c4604tr
noncomputable def c4604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4604t⟩
theorem c4604tl_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tl.values = true := by
  decide +kernel
theorem c4604tr_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tr.values = true := by
  decide +kernel
theorem c4604t_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c4604tl c4604tr (by decide +kernel) c4604tl_closed c4604tr_closed
noncomputable def c4604 : VerifiedNonhalting4 := ⟨c4604M,
  GhostNGram.check_neverHalts c4604M c4604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4604t_closed)⟩
noncomputable def c4605M : Machine 4 := unpackMachine4 1177588477
noncomputable def c4605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f3c0c83f20f3833103c4ff000c0cf030303fd
noncomputable def c4605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4605t⟩
theorem c4605t_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605t.values = true := by
  decide +kernel
noncomputable def c4605 : VerifiedNonhalting4 := ⟨c4605M,
  GhostNGram.check_neverHalts c4605M c4605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4605t_closed)⟩
noncomputable def c4606M : Machine 4 := unpackMachine4 1177596477
noncomputable def c4606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f3c0c83f20f3833103c4ff000c0cf030303fd
noncomputable def c4606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4606t⟩
theorem c4606t_closed : every (GhostNGram.checkLocal c4606M c4606S 1) c4606t.values = true := by
  decide +kernel
noncomputable def c4606 : VerifiedNonhalting4 := ⟨c4606M,
  GhostNGram.check_neverHalts c4606M c4606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4606t_closed)⟩
noncomputable def c4607M : Machine 4 := unpackMachine4 1180644477
noncomputable def c4607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30f383f2cfc80f3cccb0320cc8f0c00c0c0c03c70f2
noncomputable def c4607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4607t⟩
theorem c4607t_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607t.values = true := by
  decide +kernel
noncomputable def c4607 : VerifiedNonhalting4 := ⟨c4607M,
  GhostNGram.check_neverHalts c4607M c4607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4607t_closed)⟩
noncomputable def c4608M : Machine 4 := unpackMachine4 1183844477
noncomputable def c4608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30f383f2cfc833303cb032ccc8f0c00c0c0c03c70f2
noncomputable def c4608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4608t⟩
theorem c4608t_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608t.values = true := by
  decide +kernel
noncomputable def c4608 : VerifiedNonhalting4 := ⟨c4608M,
  GhostNGram.check_neverHalts c4608M c4608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4608t_closed)⟩
noncomputable def c4609M : Machine 4 := unpackMachine4 1190252477
noncomputable def c4609tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d240000382b46c000e51405400003820000000ca0400a9d6fb2cadaa75becb00db0003945001a001ecb1b69000040c8da40001032368800018000000000601b688000180000a0001032b688007b2c
noncomputable def c4609tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a75bd76eb689d6f5db6da4001d68ed1b00eb7ca000a001d68e36900075a3b56cb7aeb1ad5b00eb8be056cb7aeb180002debab6036c000227ad1b000089e056c03ae2f80db00eb7ca
noncomputable def c4609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 964246) c4609tl c4609tr
noncomputable def c4609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ade03ac0038000), (unpackWindows 12 3 5 0xb56c0adad1b01b6adaa005636936d2ada200340028000), c4609t⟩
theorem c4609tl_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609tl.values = true := by
  decide +kernel
theorem c4609tr_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609tr.values = true := by
  decide +kernel
theorem c4609t_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 964246) c4609tl c4609tr (by decide +kernel) c4609tl_closed c4609tr_closed
noncomputable def c4609 : VerifiedNonhalting4 := ⟨c4609M,
  GhostNGram.check_neverHalts c4609M c4609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4609t_closed)⟩
noncomputable def c4610M : Machine 4 := unpackMachine4 1190260477
noncomputable def c4610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffb3fec0c80cdc33703ec3c403103c4c0c00c0c30333000d
noncomputable def c4610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4610t⟩
theorem c4610t_closed : every (GhostNGram.checkLocal c4610M c4610S 1) c4610t.values = true := by
  decide +kernel
noncomputable def c4610 : VerifiedNonhalting4 := ⟨c4610M,
  GhostNGram.check_neverHalts c4610M c4610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4610t_closed)⟩
noncomputable def c4611M : Machine 4 := unpackMachine4 1190268477
noncomputable def c4611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8cf3c0fb03200f83fe03340f1c3c4c0c00c0c3033330cd
noncomputable def c4611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4611t⟩
theorem c4611t_closed : every (GhostNGram.checkLocal c4611M c4611S 1) c4611t.values = true := by
  decide +kernel
noncomputable def c4611 : VerifiedNonhalting4 := ⟨c4611M,
  GhostNGram.check_neverHalts c4611M c4611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4611t_closed)⟩
noncomputable def c4612M : Machine 4 := unpackMachine4 1190292477
noncomputable def c4612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ccc03333f0cc3c33cf0cffc333300fcc00330000c330300ccc33f30
noncomputable def c4612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff3000f10cf3333cc0ff3330cc0f3333f0cccc303f0c0c3333ccc
noncomputable def c4612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c4612tll c4612tlr
noncomputable def c4612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f8c33e333c8c3f233fc8cfcd300c8cccd303340ccd30f34c0f2
noncomputable def c4612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff3cc3cc33f3ccfcc0ffe33ff803fe303f8ccfe30ff830f3
noncomputable def c4612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c4612trl c4612trr
noncomputable def c4612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c4612tl c4612tr
noncomputable def c4612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c4612t⟩
theorem c4612tll_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612tll.values = true := by
  decide +kernel
theorem c4612tlr_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612tlr.values = true := by
  decide +kernel
theorem c4612tl_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c4612tll c4612tlr (by decide +kernel) c4612tll_closed c4612tlr_closed
theorem c4612trl_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612trl.values = true := by
  decide +kernel
theorem c4612trr_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612trr.values = true := by
  decide +kernel
theorem c4612tr_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c4612trl c4612trr (by decide +kernel) c4612trl_closed c4612trr_closed
theorem c4612t_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c4612tl c4612tr (by decide +kernel) c4612tl_closed c4612tr_closed
noncomputable def c4612 : VerifiedNonhalting4 := ⟨c4612M,
  GhostNGram.check_neverHalts c4612M c4612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4612t_closed)⟩
noncomputable def c4613M : Machine 4 := unpackMachine4 1190300477
noncomputable def c4613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c4613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cc73313cc70313330fcc00c4c31
noncomputable def c4613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c4613tll c4613tlr
noncomputable def c4613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f373cd3f370cd0c3730d0334ccd
noncomputable def c4613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ffb3fe33cf33ec3cb3f2c0fb0fe
noncomputable def c4613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4613trl c4613trr
noncomputable def c4613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4613tl c4613tr
noncomputable def c4613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4613t⟩
theorem c4613tll_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tll.values = true := by
  decide +kernel
theorem c4613tlr_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tlr.values = true := by
  decide +kernel
theorem c4613tl_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c4613tll c4613tlr (by decide +kernel) c4613tll_closed c4613tlr_closed
theorem c4613trl_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613trl.values = true := by
  decide +kernel
theorem c4613trr_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613trr.values = true := by
  decide +kernel
theorem c4613tr_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4613trl c4613trr (by decide +kernel) c4613trl_closed c4613trr_closed
theorem c4613t_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4613tl c4613tr (by decide +kernel) c4613tl_closed c4613tr_closed
noncomputable def c4613 : VerifiedNonhalting4 := ⟨c4613M,
  GhostNGram.check_neverHalts c4613M c4613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4613t_closed)⟩
noncomputable def c4614M : Machine 4 := unpackMachine4 1190316477
noncomputable def c4614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8c0f2003c433ccccf30c0cd0c330330cccc30300c000c33030cc03330cc
noncomputable def c4614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f3ccfcc30f30cccf3333cc3ccc3fe03ff8ccfe303f80cfe00ff8cffe
noncomputable def c4614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c4614tl c4614tr
noncomputable def c4614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c4614t⟩
theorem c4614tl_closed : every (GhostNGram.checkLocal c4614M c4614S 2) c4614tl.values = true := by
  decide +kernel
theorem c4614tr_closed : every (GhostNGram.checkLocal c4614M c4614S 2) c4614tr.values = true := by
  decide +kernel
theorem c4614t_closed : every (GhostNGram.checkLocal c4614M c4614S 2) c4614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c4614tl c4614tr (by decide +kernel) c4614tl_closed c4614tr_closed
noncomputable def c4614 : VerifiedNonhalting4 := ⟨c4614M,
  GhostNGram.check_neverHalts c4614M c4614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4614t_closed)⟩
noncomputable def c4615M : Machine 4 := unpackMachine4 1190332477
noncomputable def c4615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe33cf03ec3f70320ff80f1c3c4c0c00c0c3033300fd
noncomputable def c4615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4615t⟩
theorem c4615t_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615t.values = true := by
  decide +kernel
noncomputable def c4615 : VerifiedNonhalting4 := ⟨c4615M,
  GhostNGram.check_neverHalts c4615M c4615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4615t_closed)⟩
noncomputable def c4616M : Machine 4 := unpackMachine4 1190340477
noncomputable def c4616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c70f13030ccc00c0c30f0c3ccc
noncomputable def c4616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf3fe3ffbffec0cb03ec3f4cfdf3f43fe
noncomputable def c4616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4616tl c4616tr
noncomputable def c4616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4616t⟩
theorem c4616tl_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616tl.values = true := by
  decide +kernel
theorem c4616tr_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616tr.values = true := by
  decide +kernel
theorem c4616t_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4616tl c4616tr (by decide +kernel) c4616tl_closed c4616tr_closed
noncomputable def c4616 : VerifiedNonhalting4 := ⟨c4616M,
  GhostNGram.check_neverHalts c4616M c4616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4616t_closed)⟩
noncomputable def c4617M : Machine 4 := unpackMachine4 1190348477
noncomputable def c4617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd3030ccc00c0c30f0c3ccc
noncomputable def c4617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3f0f83fec0cb03e30fb3fe
noncomputable def c4617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4617tl c4617tr
noncomputable def c4617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4617t⟩
theorem c4617tl_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617tl.values = true := by
  decide +kernel
theorem c4617tr_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617tr.values = true := by
  decide +kernel
theorem c4617t_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4617tl c4617tr (by decide +kernel) c4617tl_closed c4617tr_closed
noncomputable def c4617 : VerifiedNonhalting4 := ⟨c4617M,
  GhostNGram.check_neverHalts c4617M c4617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4617t_closed)⟩
noncomputable def c4618M : Machine 4 := unpackMachine4 1190372477
noncomputable def c4618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c4618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7fcc0f333cc3f300f1
noncomputable def c4618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4618tll c4618tlr
noncomputable def c4618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdffc40fdc3f73fd
noncomputable def c4618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cf3fe03fb0fe0ff8ffe
noncomputable def c4618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4618trl c4618trr
noncomputable def c4618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4618tl c4618tr
noncomputable def c4618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4618t⟩
theorem c4618tll_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tll.values = true := by
  decide +kernel
theorem c4618tlr_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tlr.values = true := by
  decide +kernel
theorem c4618tl_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4618tll c4618tlr (by decide +kernel) c4618tll_closed c4618tlr_closed
theorem c4618trl_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618trl.values = true := by
  decide +kernel
theorem c4618trr_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618trr.values = true := by
  decide +kernel
theorem c4618tr_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4618trl c4618trr (by decide +kernel) c4618trl_closed c4618trr_closed
theorem c4618t_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4618tl c4618tr (by decide +kernel) c4618tl_closed c4618tr_closed
noncomputable def c4618 : VerifiedNonhalting4 := ⟨c4618M,
  GhostNGram.check_neverHalts c4618M c4618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4618t_closed)⟩
noncomputable def c4619M : Machine 4 := unpackMachine4 1190380477
noncomputable def c4619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13333ccc00c0c3030300f1
noncomputable def c4619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3c0f83fe03f70fdc0cb3fe
noncomputable def c4619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4619tl c4619tr
noncomputable def c4619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4619t⟩
theorem c4619tl_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619tl.values = true := by
  decide +kernel
theorem c4619tr_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619tr.values = true := by
  decide +kernel
theorem c4619t_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4619tl c4619tr (by decide +kernel) c4619tl_closed c4619tr_closed
noncomputable def c4619 : VerifiedNonhalting4 := ⟨c4619M,
  GhostNGram.check_neverHalts c4619M c4619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4619t_closed)⟩
noncomputable def c4620M : Machine 4 := unpackMachine4 1190396477
noncomputable def c4620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f433ccccf3000f1cc03030cc000c330300c03330cc
noncomputable def c4620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcc30f3cc3cc33f330ff80ffe300f8c0fe00ff8cffe
noncomputable def c4620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4620tl c4620tr
noncomputable def c4620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c4620t⟩
theorem c4620tl_closed : every (GhostNGram.checkLocal c4620M c4620S 2) c4620tl.values = true := by
  decide +kernel
theorem c4620tr_closed : every (GhostNGram.checkLocal c4620M c4620S 2) c4620tr.values = true := by
  decide +kernel
theorem c4620t_closed : every (GhostNGram.checkLocal c4620M c4620S 2) c4620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4620tl c4620tr (by decide +kernel) c4620tl_closed c4620tr_closed
noncomputable def c4620 : VerifiedNonhalting4 := ⟨c4620M,
  GhostNGram.check_neverHalts c4620M c4620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4620t_closed)⟩
noncomputable def c4621M : Machine 4 := unpackMachine4 1193460477
noncomputable def c4621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffb3fe33340cdc33703200340f1c3c4c0c00c0c3000c700d
noncomputable def c4621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4621t⟩
theorem c4621t_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621t.values = true := by
  decide +kernel
noncomputable def c4621 : VerifiedNonhalting4 := ⟨c4621M,
  GhostNGram.check_neverHalts c4621M c4621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4621t_closed)⟩
noncomputable def c4622M : Machine 4 := unpackMachine4 1193468477
noncomputable def c4622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8cf3c0cb03e0ff80f1c3c4c0c00c3c3030c4ccd
noncomputable def c4622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4622t⟩
theorem c4622t_closed : every (GhostNGram.checkLocal c4622M c4622S 1) c4622t.values = true := by
  decide +kernel
noncomputable def c4622 : VerifiedNonhalting4 := ⟨c4622M,
  GhostNGram.check_neverHalts c4622M c4622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4622t_closed)⟩
noncomputable def c4623M : Machine 4 := unpackMachine4 1193492477
noncomputable def c4623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f303c83f20ff8ccd3f3430c00c0c0c03c7032
noncomputable def c4623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4623t⟩
theorem c4623t_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623t.values = true := by
  decide +kernel
noncomputable def c4623 : VerifiedNonhalting4 := ⟨c4623M,
  GhostNGram.check_neverHalts c4623M c4623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4623t_closed)⟩
noncomputable def c4624M : Machine 4 := unpackMachine4 1193500477
noncomputable def c4624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c34f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c4624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3f20ff8cf3c0cb33233343cd3f370f2
noncomputable def c4624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4624tl c4624tr
noncomputable def c4624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4624t⟩
theorem c4624tl_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624tl.values = true := by
  decide +kernel
theorem c4624tr_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624tr.values = true := by
  decide +kernel
theorem c4624t_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4624tl c4624tr (by decide +kernel) c4624tl_closed c4624tr_closed
noncomputable def c4624 : VerifiedNonhalting4 := ⟨c4624M,
  GhostNGram.check_neverHalts c4624M c4624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4624t_closed)⟩
noncomputable def c4625M : Machine 4 := unpackMachine4 1193508477
noncomputable def c4625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c0cf030cf1
noncomputable def c4625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cc3fe0cf8f3efcf8ffe
noncomputable def c4625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4625tl c4625tr
noncomputable def c4625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4625t⟩
theorem c4625tl_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tl.values = true := by
  decide +kernel
theorem c4625tr_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tr.values = true := by
  decide +kernel
theorem c4625t_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4625tl c4625tr (by decide +kernel) c4625tl_closed c4625tr_closed
noncomputable def c4625 : VerifiedNonhalting4 := ⟨c4625M,
  GhostNGram.check_neverHalts c4625M c4625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4625t_closed)⟩
noncomputable def c4626M : Machine 4 := unpackMachine4 1193532477
noncomputable def c4626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30ff8ffefff8cfdf3f7c0c00c0c0c03c7032
noncomputable def c4626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4626t⟩
theorem c4626t_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626t.values = true := by
  decide +kernel
noncomputable def c4626 : VerifiedNonhalting4 := ⟨c4626M,
  GhostNGram.check_neverHalts c4626M c4626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4626t_closed)⟩
noncomputable def c4627M : Machine 4 := unpackMachine4 1193540477
noncomputable def c4627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ffb0320ffbffe33f40f1f0f4c0c00c3c30f0c7cfd
noncomputable def c4627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4627t⟩
theorem c4627t_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627t.values = true := by
  decide +kernel
noncomputable def c4627 : VerifiedNonhalting4 := ⟨c4627M,
  GhostNGram.check_neverHalts c4627M c4627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4627t_closed)⟩
noncomputable def c4628M : Machine 4 := unpackMachine4 1193548477
noncomputable def c4628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ffbc3e0ffbffef3f40f133f4c0c00c3c30f0c7032
noncomputable def c4628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4628t⟩
theorem c4628t_closed : every (GhostNGram.checkLocal c4628M c4628S 1) c4628t.values = true := by
  decide +kernel
noncomputable def c4628 : VerifiedNonhalting4 := ⟨c4628M,
  GhostNGram.check_neverHalts c4628M c4628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4628t_closed)⟩
noncomputable def c4629M : Machine 4 := unpackMachine4 1193572477
noncomputable def c4629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8cfdc0c80fe03c43cc30c4c0c00c3c300330c3d
noncomputable def c4629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4629t⟩
theorem c4629t_closed : every (GhostNGram.checkLocal c4629M c4629S 1) c4629t.values = true := by
  decide +kernel
noncomputable def c4629 : VerifiedNonhalting4 := ⟨c4629M,
  GhostNGram.check_neverHalts c4629M c4629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4629t_closed)⟩
noncomputable def c4630M : Machine 4 := unpackMachine4 1193580477
noncomputable def c4630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f7ff130f73f1c3c43f13fc4c313f33fcc3330030f0c0c0cf3300f1
noncomputable def c4630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fff8cf3cffb0fe0ff8ffec0c8ffdfff43fd33f7cfdcff703e
noncomputable def c4630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4630tl c4630tr
noncomputable def c4630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4630t⟩
theorem c4630tl_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630tl.values = true := by
  decide +kernel
theorem c4630tr_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630tr.values = true := by
  decide +kernel
theorem c4630t_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4630tl c4630tr (by decide +kernel) c4630tl_closed c4630tr_closed
noncomputable def c4630 : VerifiedNonhalting4 := ⟨c4630M,
  GhostNGram.check_neverHalts c4630M c4630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4630t_closed)⟩
noncomputable def c4631M : Machine 4 := unpackMachine4 1193588477
noncomputable def c4631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c83fe03c40303030cfd
noncomputable def c4631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4631t⟩
theorem c4631t_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631t.values = true := by
  decide +kernel
noncomputable def c4631 : VerifiedNonhalting4 := ⟨c4631M,
  GhostNGram.check_neverHalts c4631M c4631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4631t_closed)⟩
noncomputable def c4632M : Machine 4 := unpackMachine4 8876644477
noncomputable def c4632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f0c80f2c3cbf0c03c430c00c0c0c3c33032
noncomputable def c4632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0fccff3ffcfffe33cc3fe33fbcfe3ffbcf3
noncomputable def c4632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4632tl c4632tr
noncomputable def c4632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4632t⟩
theorem c4632tl_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tl.values = true := by
  decide +kernel
theorem c4632tr_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tr.values = true := by
  decide +kernel
theorem c4632t_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4632tl c4632tr (by decide +kernel) c4632tl_closed c4632tr_closed
noncomputable def c4632 : VerifiedNonhalting4 := ⟨c4632M,
  GhostNGram.check_neverHalts c4632M c4632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4632t_closed)⟩
noncomputable def c4633M : Machine 4 := unpackMachine4 21676644477
noncomputable def c4633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ec3c7032f0c8fccff303cc00c0c0ccf300f1
noncomputable def c4633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe33cfcf30ffb3fec3f8cfef3f8ffe
noncomputable def c4633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4633tl c4633tr
noncomputable def c4633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4633t⟩
theorem c4633tl_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633tl.values = true := by
  decide +kernel
theorem c4633tr_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633tr.values = true := by
  decide +kernel
theorem c4633t_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4633tl c4633tr (by decide +kernel) c4633tl_closed c4633tr_closed
noncomputable def c4633 : VerifiedNonhalting4 := ⟨c4633M,
  GhostNGram.check_neverHalts c4633M c4633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4633t_closed)⟩
noncomputable def c4634M : Machine 4 := unpackMachine4 8879844477
noncomputable def c4634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff8cf30fcf03203c830c00c0c0c03c43f2
noncomputable def c4634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4634t⟩
theorem c4634t_closed : every (GhostNGram.checkLocal c4634M c4634S 1) c4634t.values = true := by
  decide +kernel
noncomputable def c4634 : VerifiedNonhalting4 := ⟨c4634M,
  GhostNGram.check_neverHalts c4634M c4634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4634t_closed)⟩
noncomputable def c4635M : Machine 4 := unpackMachine4 15279844477
noncomputable def c4635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff8cf3f3cf0320ffbc0c00c0c0c03c4ffe
noncomputable def c4635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4635t⟩
theorem c4635t_closed : every (GhostNGram.checkLocal c4635M c4635S 1) c4635t.values = true := by
  decide +kernel
noncomputable def c4635 : VerifiedNonhalting4 := ⟨c4635M,
  GhostNGram.check_neverHalts c4635M c4635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4635t_closed)⟩
noncomputable def c4636M : Machine 4 := unpackMachine4 21679844477
noncomputable def c4636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33cc0f1c0c80cc00c0c0c0f3003e
noncomputable def c4636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4636t⟩
theorem c4636t_closed : every (GhostNGram.checkLocal c4636M c4636S 1) c4636t.values = true := by
  decide +kernel
noncomputable def c4636 : VerifiedNonhalting4 := ⟨c4636M,
  GhostNGram.check_neverHalts c4636M c4636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4636t_closed)⟩
noncomputable def c4637M : Machine 4 := unpackMachine4 1206252477
noncomputable def c4637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f300cc33303cc0fc0ff000c00f033c0c0c
noncomputable def c4637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf0fe0ffb3fe00fb03e0fc43cdc0c80fe
noncomputable def c4637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4637tl c4637tr
noncomputable def c4637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4637t⟩
theorem c4637tl_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637tl.values = true := by
  decide +kernel
theorem c4637tr_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637tr.values = true := by
  decide +kernel
theorem c4637t_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4637tl c4637tr (by decide +kernel) c4637tl_closed c4637tr_closed
noncomputable def c4637 : VerifiedNonhalting4 := ⟨c4637M,
  GhostNGram.check_neverHalts c4637M c4637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4637t_closed)⟩
noncomputable def c4638M : Machine 4 := unpackMachine4 1206260477
noncomputable def c4638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc3f300310fc0ff000c0c3033c0c0c
noncomputable def c4638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c3f83fecffb03200340cd0f3703e
noncomputable def c4638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4638tl c4638tr
noncomputable def c4638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4638t⟩
theorem c4638tl_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638tl.values = true := by
  decide +kernel
theorem c4638tr_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638tr.values = true := by
  decide +kernel
theorem c4638t_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4638tl c4638tr (by decide +kernel) c4638tl_closed c4638tr_closed
noncomputable def c4638 : VerifiedNonhalting4 := ⟨c4638M,
  GhostNGram.check_neverHalts c4638M c4638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4638t_closed)⟩
noncomputable def c4639M : Machine 4 := unpackMachine4 1206268477
noncomputable def c4639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3fecff80fe0f37032c0fb0fe
noncomputable def c4639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4639tl c4639tr
noncomputable def c4639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4639t⟩
theorem c4639tl_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639tl.values = true := by
  decide +kernel
theorem c4639tr_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639tr.values = true := by
  decide +kernel
theorem c4639t_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4639tl c4639tr (by decide +kernel) c4639tl_closed c4639tr_closed
noncomputable def c4639 : VerifiedNonhalting4 := ⟨c4639M,
  GhostNGram.check_neverHalts c4639M c4639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4639t_closed)⟩
noncomputable def c4640M : Machine 4 := unpackMachine4 1206292477
noncomputable def c4640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc0fc0ff000c033033c0c0c
noncomputable def c4640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf0fe0ffb3fecfcb03ec0cb332c3cb33e
noncomputable def c4640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4640tl c4640tr
noncomputable def c4640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4640t⟩
theorem c4640tl_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640tl.values = true := by
  decide +kernel
theorem c4640tr_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640tr.values = true := by
  decide +kernel
theorem c4640t_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4640tl c4640tr (by decide +kernel) c4640tl_closed c4640tr_closed
noncomputable def c4640 : VerifiedNonhalting4 := ⟨c4640M,
  GhostNGram.check_neverHalts c4640M c4640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4640t_closed)⟩
noncomputable def c4641M : Machine 4 := unpackMachine4 1206300477
noncomputable def c4641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3fecffb03e0fc43cdc0cb0fe
noncomputable def c4641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4641tl c4641tr
noncomputable def c4641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4641t⟩
theorem c4641tl_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641tl.values = true := by
  decide +kernel
theorem c4641tr_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641tr.values = true := by
  decide +kernel
theorem c4641t_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4641tl c4641tr (by decide +kernel) c4641tl_closed c4641tr_closed
noncomputable def c4641 : VerifiedNonhalting4 := ⟨c4641M,
  GhostNGram.check_neverHalts c4641M c4641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4641t_closed)⟩
noncomputable def c4642M : Machine 4 := unpackMachine4 1206308477
noncomputable def c4642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc83f13f300f10f34c0c3c303f000c0cf03fc0ccc
noncomputable def c4642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3cff80f333cf33ec3fb3f2c3c83f2c0f83fe
noncomputable def c4642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4642tl c4642tr
noncomputable def c4642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4642t⟩
theorem c4642tl_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642tl.values = true := by
  decide +kernel
theorem c4642tr_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642tr.values = true := by
  decide +kernel
theorem c4642t_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4642tl c4642tr (by decide +kernel) c4642tl_closed c4642tr_closed
noncomputable def c4642 : VerifiedNonhalting4 := ⟨c4642M,
  GhostNGram.check_neverHalts c4642M c4642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4642t_closed)⟩
noncomputable def c4643M : Machine 4 := unpackMachine4 1206316477
noncomputable def c4643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032ccc83f13f300f10f34c0c3c303f000c0cf03fc0ccc
noncomputable def c4643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3cff833333cf33ec3fb3f2c3c83f2c0f83fe
noncomputable def c4643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4643tl c4643tr
noncomputable def c4643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4643t⟩
theorem c4643tl_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tl.values = true := by
  decide +kernel
theorem c4643tr_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tr.values = true := by
  decide +kernel
theorem c4643t_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4643tl c4643tr (by decide +kernel) c4643tl_closed c4643tr_closed
noncomputable def c4643 : VerifiedNonhalting4 := ⟨c4643M,
  GhostNGram.check_neverHalts c4643M c4643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4643t_closed)⟩
noncomputable def c4644M : Machine 4 := unpackMachine4 1206332477
noncomputable def c4644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3fecffb03e0ff7032c3f80f13330fcc3fc003033c03f030303f1
noncomputable def c4644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4644t⟩
theorem c4644t_closed : every (GhostNGram.checkLocal c4644M c4644S 1) c4644t.values = true := by
  decide +kernel
noncomputable def c4644 : VerifiedNonhalting4 := ⟨c4644M,
  GhostNGram.check_neverHalts c4644M c4644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4644t_closed)⟩
noncomputable def c4645M : Machine 4 := unpackMachine4 1206340477
noncomputable def c4645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1f0c40f13f30ccc0f33fccffc03f03fc0cf000c3c30f3c0c0c
noncomputable def c4645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fff8cf3cffb0fe0ff8ffec0fbffdc0c83fd33f7cfd3ff40fe
noncomputable def c4645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4645tl c4645tr
noncomputable def c4645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4645t⟩
theorem c4645tl_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645tl.values = true := by
  decide +kernel
theorem c4645tr_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645tr.values = true := by
  decide +kernel
theorem c4645t_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4645tl c4645tr (by decide +kernel) c4645tl_closed c4645tr_closed
noncomputable def c4645 : VerifiedNonhalting4 := ⟨c4645M,
  GhostNGram.check_neverHalts c4645M c4645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4645t_closed)⟩
noncomputable def c4646M : Machine 4 := unpackMachine4 1206348477
noncomputable def c4646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ffb3fe3ffb0fec0cb03e03f8cfe
noncomputable def c4646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4646tl c4646tr
noncomputable def c4646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4646t⟩
theorem c4646tl_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646tl.values = true := by
  decide +kernel
theorem c4646tr_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646tr.values = true := by
  decide +kernel
theorem c4646t_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4646tl c4646tr (by decide +kernel) c4646tl_closed c4646tr_closed
noncomputable def c4646 : VerifiedNonhalting4 := ⟨c4646M,
  GhostNGram.check_neverHalts c4646M c4646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4646t_closed)⟩
noncomputable def c4647M : Machine 4 := unpackMachine4 1206372477
noncomputable def c4647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3fecffb03e0ff7032c3f80f13330fcc3fc003033c03f030303f1
noncomputable def c4647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4647t⟩
theorem c4647t_closed : every (GhostNGram.checkLocal c4647M c4647S 1) c4647t.values = true := by
  decide +kernel
noncomputable def c4647 : VerifiedNonhalting4 := ⟨c4647M,
  GhostNGram.check_neverHalts c4647M c4647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4647t_closed)⟩
noncomputable def c4648M : Machine 4 := unpackMachine4 1206380477
noncomputable def c4648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3fecffb03e0ff7032c3f80f13330fcc3fc003033c03f030303f1
noncomputable def c4648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4648t⟩
theorem c4648t_closed : every (GhostNGram.checkLocal c4648M c4648S 1) c4648t.values = true := by
  decide +kernel
noncomputable def c4648 : VerifiedNonhalting4 := ⟨c4648M,
  GhostNGram.check_neverHalts c4648M c4648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4648t_closed)⟩
noncomputable def c4649M : Machine 4 := unpackMachine4 1206388477
noncomputable def c4649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fe33cf0fec0c83f2c0f83fe
noncomputable def c4649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4649tl c4649tr
noncomputable def c4649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4649t⟩
theorem c4649tl_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649tl.values = true := by
  decide +kernel
theorem c4649tr_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649tr.values = true := by
  decide +kernel
theorem c4649t_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4649tl c4649tr (by decide +kernel) c4649tl_closed c4649tr_closed
noncomputable def c4649 : VerifiedNonhalting4 := ⟨c4649M,
  GhostNGram.check_neverHalts c4649M c4649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4649t_closed)⟩
noncomputable def c4650M : Machine 4 := unpackMachine4 1206396477
noncomputable def c4650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fe33cf0fec0c83f2c0f83fe
noncomputable def c4650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4650tl c4650tr
noncomputable def c4650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4650t⟩
theorem c4650tl_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tl.values = true := by
  decide +kernel
theorem c4650tr_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tr.values = true := by
  decide +kernel
theorem c4650t_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4650tl c4650tr (by decide +kernel) c4650tl_closed c4650tr_closed
noncomputable def c4650 : VerifiedNonhalting4 := ⟨c4650M,
  GhostNGram.check_neverHalts c4650M c4650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4650t_closed)⟩
noncomputable def c4651M : Machine 4 := unpackMachine4 1209452477
noncomputable def c4651tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cccf3300cc00c0c0cf0330cc
noncomputable def c4651tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f13f33fcc03c4cf1
noncomputable def c4651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c4651tll c4651tlr
noncomputable def c4651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cf3fec3f83fe3ffb03ec0c803e3f37ff10f373cdff340fe
noncomputable def c4651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4651tl c4651tr
noncomputable def c4651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4651t⟩
theorem c4651tll_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tll.values = true := by
  decide +kernel
theorem c4651tlr_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tlr.values = true := by
  decide +kernel
theorem c4651tl_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c4651tll c4651tlr (by decide +kernel) c4651tll_closed c4651tlr_closed
theorem c4651tr_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tr.values = true := by
  decide +kernel
theorem c4651t_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4651tl c4651tr (by decide +kernel) c4651tl_closed c4651tr_closed
noncomputable def c4651 : VerifiedNonhalting4 := ⟨c4651M,
  GhostNGram.check_neverHalts c4651M c4651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4651t_closed)⟩
noncomputable def c4652M : Machine 4 := unpackMachine4 1209460477
noncomputable def c4652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc4cf103c70f1f3c7fccf330fccf03003030c0c0c3330031
noncomputable def c4652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cf3fec3f83fe3ffb0323f37fcd0f3400d03370cdcf3703e
noncomputable def c4652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4652tl c4652tr
noncomputable def c4652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4652t⟩
theorem c4652tl_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652tl.values = true := by
  decide +kernel
theorem c4652tr_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652tr.values = true := by
  decide +kernel
theorem c4652t_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4652tl c4652tr (by decide +kernel) c4652tl_closed c4652tr_closed
noncomputable def c4652 : VerifiedNonhalting4 := ⟨c4652M,
  GhostNGram.check_neverHalts c4652M c4652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4652t_closed)⟩
noncomputable def c4653M : Machine 4 := unpackMachine4 1209468477
noncomputable def c4653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3cff8ffefff80fec3fb0323f37fcdc0f83fe
noncomputable def c4653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4653tl c4653tr
noncomputable def c4653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4653t⟩
theorem c4653tl_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653tl.values = true := by
  decide +kernel
theorem c4653tr_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653tr.values = true := by
  decide +kernel
theorem c4653t_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4653tl c4653tr (by decide +kernel) c4653tl_closed c4653tr_closed
noncomputable def c4653 : VerifiedNonhalting4 := ⟨c4653M,
  GhostNGram.check_neverHalts c4653M c4653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4653t_closed)⟩
noncomputable def c4654M : Machine 4 := unpackMachine4 1209492477
noncomputable def c4654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c0330303030c
noncomputable def c4654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3fc7ff10f37cf1ff300f133c43f1
noncomputable def c4654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4654tll c4654tlr
noncomputable def c4654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fecfcb03eccfb0f2c0cb33203c83f2
noncomputable def c4654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3cff8ffefffbcf3
noncomputable def c4654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4654trl c4654trr
noncomputable def c4654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4654tl c4654tr
noncomputable def c4654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4654t⟩
theorem c4654tll_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tll.values = true := by
  decide +kernel
theorem c4654tlr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tlr.values = true := by
  decide +kernel
theorem c4654tl_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4654tll c4654tlr (by decide +kernel) c4654tll_closed c4654tlr_closed
theorem c4654trl_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654trl.values = true := by
  decide +kernel
theorem c4654trr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654trr.values = true := by
  decide +kernel
theorem c4654tr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4654trl c4654trr (by decide +kernel) c4654trl_closed c4654trr_closed
theorem c4654t_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4654tl c4654tr (by decide +kernel) c4654tl_closed c4654tr_closed
noncomputable def c4654 : VerifiedNonhalting4 := ⟨c4654M,
  GhostNGram.check_neverHalts c4654M c4654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4654t_closed)⟩
noncomputable def c4655M : Machine 4 := unpackMachine4 1209500477
noncomputable def c4655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c4655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd30343f13fc7ff103c4cf1ff300310cc7cf1
noncomputable def c4655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4655tll c4655tlr
noncomputable def c4655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcbfcdc0cb33203343cd0c34f0dfc34fcd
noncomputable def c4655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cff8ffeccfb0fe0ffbffe
noncomputable def c4655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4655trl c4655trr
noncomputable def c4655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4655tl c4655tr
noncomputable def c4655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4655t⟩
theorem c4655tll_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tll.values = true := by
  decide +kernel
theorem c4655tlr_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tlr.values = true := by
  decide +kernel
theorem c4655tl_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4655tll c4655tlr (by decide +kernel) c4655tll_closed c4655tlr_closed
theorem c4655trl_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655trl.values = true := by
  decide +kernel
theorem c4655trr_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655trr.values = true := by
  decide +kernel
theorem c4655tr_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4655trl c4655trr (by decide +kernel) c4655trl_closed c4655trr_closed
theorem c4655t_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4655tl c4655tr (by decide +kernel) c4655tl_closed c4655tr_closed
noncomputable def c4655 : VerifiedNonhalting4 := ⟨c4655M,
  GhostNGram.check_neverHalts c4655M c4655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4655t_closed)⟩
noncomputable def c4656M : Machine 4 := unpackMachine4 1209508477
noncomputable def c4656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c4656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdffc40cdf3c43f13fc4ccd
noncomputable def c4656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4656tll c4656tlr
noncomputable def c4656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3e0fcb3f20ccb332c3cb03e
noncomputable def c4656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fff80f30ffb3fe3ff8cf3
noncomputable def c4656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4656trl c4656trr
noncomputable def c4656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4656tl c4656tr
noncomputable def c4656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4656t⟩
theorem c4656tll_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tll.values = true := by
  decide +kernel
theorem c4656tlr_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tlr.values = true := by
  decide +kernel
theorem c4656tl_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4656tll c4656tlr (by decide +kernel) c4656tll_closed c4656tlr_closed
theorem c4656trl_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656trl.values = true := by
  decide +kernel
theorem c4656trr_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656trr.values = true := by
  decide +kernel
theorem c4656tr_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4656trl c4656trr (by decide +kernel) c4656trl_closed c4656trr_closed
theorem c4656t_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4656tl c4656tr (by decide +kernel) c4656tl_closed c4656tr_closed
noncomputable def c4656 : VerifiedNonhalting4 := ⟨c4656M,
  GhostNGram.check_neverHalts c4656M c4656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4656t_closed)⟩
noncomputable def c4657M : Machine 4 := unpackMachine4 1209532477
noncomputable def c4657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3cff8ffefffb03ec3fbffd0ff4ffdc0c83fe
noncomputable def c4657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4657tl c4657tr
noncomputable def c4657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4657t⟩
theorem c4657tl_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657tl.values = true := by
  decide +kernel
theorem c4657tr_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657tr.values = true := by
  decide +kernel
theorem c4657t_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4657tl c4657tr (by decide +kernel) c4657tl_closed c4657tr_closed
noncomputable def c4657 : VerifiedNonhalting4 := ⟨c4657M,
  GhostNGram.check_neverHalts c4657M c4657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4657t_closed)⟩
noncomputable def c4658M : Machine 4 := unpackMachine4 1209540477
noncomputable def c4658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff10fc4ff133c7c3103c7cf13f30cccf330c0c00c3c30f033fcc
noncomputable def c4658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff83fecffbffec0fbffdc0c83fd33f7cfd3ff70fe
noncomputable def c4658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4658tl c4658tr
noncomputable def c4658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4658t⟩
theorem c4658tl_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tl.values = true := by
  decide +kernel
theorem c4658tr_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tr.values = true := by
  decide +kernel
theorem c4658t_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4658tl c4658tr (by decide +kernel) c4658tl_closed c4658tr_closed
noncomputable def c4658 : VerifiedNonhalting4 := ⟨c4658M,
  GhostNGram.check_neverHalts c4658M c4658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4658t_closed)⟩
noncomputable def c4659M : Machine 4 := unpackMachine4 1209548477
noncomputable def c4659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccffe0ffb3fefffb0fe33fb0323ff7ffdc0fbcfe
noncomputable def c4659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4659tl c4659tr
noncomputable def c4659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4659t⟩
theorem c4659tl_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659tl.values = true := by
  decide +kernel
theorem c4659tr_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659tr.values = true := by
  decide +kernel
theorem c4659t_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4659tl c4659tr (by decide +kernel) c4659tl_closed c4659tr_closed
noncomputable def c4659 : VerifiedNonhalting4 := ⟨c4659M,
  GhostNGram.check_neverHalts c4659M c4659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4659t_closed)⟩
noncomputable def c4660M : Machine 4 := unpackMachine4 1209572477
noncomputable def c4660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7fcc03c7cf10f30cccf330c0c00c03f0f030fcc
noncomputable def c4660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccffe0ffb3fefffb03e03fbffd0ff4ffdc0cb0fe
noncomputable def c4660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4660tl c4660tr
noncomputable def c4660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4660t⟩
theorem c4660tl_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660tl.values = true := by
  decide +kernel
theorem c4660tr_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660tr.values = true := by
  decide +kernel
theorem c4660t_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4660tl c4660tr (by decide +kernel) c4660tl_closed c4660tr_closed
noncomputable def c4660 : VerifiedNonhalting4 := ⟨c4660M,
  GhostNGram.check_neverHalts c4660M c4660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4660t_closed)⟩
noncomputable def c4661M : Machine 4 := unpackMachine4 1209580477
noncomputable def c4661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3cff8ffefffb03ec3fbffd0ff4ffdc0c83fe
noncomputable def c4661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4661tl c4661tr
noncomputable def c4661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4661t⟩
theorem c4661tl_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661tl.values = true := by
  decide +kernel
theorem c4661tr_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661tr.values = true := by
  decide +kernel
theorem c4661t_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4661tl c4661tr (by decide +kernel) c4661tl_closed c4661tr_closed
noncomputable def c4661 : VerifiedNonhalting4 := ⟨c4661M,
  GhostNGram.check_neverHalts c4661M c4661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4661t_closed)⟩
noncomputable def c4662M : Machine 4 := unpackMachine4 1209588477
noncomputable def c4662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf30fcfffecff8ffe33cf03ec3fb0323ff7ffd0fc83fe
noncomputable def c4662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4662tl c4662tr
noncomputable def c4662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4662t⟩
theorem c4662tl_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662tl.values = true := by
  decide +kernel
theorem c4662tr_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662tr.values = true := by
  decide +kernel
theorem c4662t_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4662tl c4662tr (by decide +kernel) c4662tl_closed c4662tr_closed
noncomputable def c4662 : VerifiedNonhalting4 := ⟨c4662M,
  GhostNGram.check_neverHalts c4662M c4662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4662t_closed)⟩
noncomputable def c4663M : Machine 4 := unpackMachine4 1212644477
noncomputable def c4663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cf03200c0c0c03c43f2
noncomputable def c4663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4663t⟩
theorem c4663t_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663t.values = true := by
  decide +kernel
noncomputable def c4663 : VerifiedNonhalting4 := ⟨c4663M,
  GhostNGram.check_neverHalts c4663M c4663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4663t_closed)⟩
noncomputable def c4664M : Machine 4 := unpackMachine4 1215844477
noncomputable def c4664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cf03200c0c0c03c43f2
noncomputable def c4664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4664t⟩
theorem c4664t_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664t.values = true := by
  decide +kernel
noncomputable def c4664 : VerifiedNonhalting4 := ⟨c4664M,
  GhostNGram.check_neverHalts c4664M c4664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4664t_closed)⟩
noncomputable def c4665M : Machine 4 := unpackMachine4 2518244477
noncomputable def c4665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00e33cc0f100c0c0c0333032
noncomputable def c4665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4665t⟩
theorem c4665t_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665t.values = true := by
  decide +kernel
noncomputable def c4665 : VerifiedNonhalting4 := ⟨c4665M,
  GhostNGram.check_neverHalts c4665M c4665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4665t_closed)⟩
noncomputable def c4666M : Machine 4 := unpackMachine4 3779052477
noncomputable def c4666t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc03cf003cc30f300fcc00cd000c8300c000c0000c003c4c032
noncomputable def c4666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c4666t⟩
theorem c4666t_closed : every (GhostNGram.checkLocal c4666M c4666S 2) c4666t.values = true := by
  decide +kernel
noncomputable def c4666 : VerifiedNonhalting4 := ⟨c4666M,
  GhostNGram.check_neverHalts c4666M c4666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4666t_closed)⟩
noncomputable def c4667M : Machine 4 := unpackMachine4 3779060477
noncomputable def c4667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0cdc0c8cf300c40f100c0c30303000d
noncomputable def c4667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4667t⟩
theorem c4667t_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667t.values = true := by
  decide +kernel
noncomputable def c4667 : VerifiedNonhalting4 := ⟨c4667M,
  GhostNGram.check_neverHalts c4667M c4667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4667t_closed)⟩
noncomputable def c4668M : Machine 4 := unpackMachine4 3779076477
noncomputable def c4668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03233cc00f00c40f100c0c3030300cd
noncomputable def c4668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4668t⟩
theorem c4668t_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668t.values = true := by
  decide +kernel
noncomputable def c4668 : VerifiedNonhalting4 := ⟨c4668M,
  GhostNGram.check_neverHalts c4668M c4668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4668t_closed)⟩
noncomputable def c4669M : Machine 4 := unpackMachine4 3779092477
noncomputable def c4669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cfcfcb332c3c8cf30f340f10334c0c00c03303c33032
noncomputable def c4669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4669t⟩
theorem c4669t_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669t.values = true := by
  decide +kernel
noncomputable def c4669 : VerifiedNonhalting4 := ⟨c4669M,
  GhostNGram.check_neverHalts c4669M c4669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4669t_closed)⟩
noncomputable def c4670M : Machine 4 := unpackMachine4 3779132477
noncomputable def c4670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cfc0c8cf303c403030300fd
noncomputable def c4670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4670t⟩
theorem c4670t_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670t.values = true := by
  decide +kernel
noncomputable def c4670 : VerifiedNonhalting4 := ⟨c4670M,
  GhostNGram.check_neverHalts c4670M c4670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4670t_closed)⟩
noncomputable def c4671M : Machine 4 := unpackMachine4 3779140477
noncomputable def c4671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c3c3030300f1
noncomputable def c4671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf333f7cfdc0cbcf3
noncomputable def c4671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4671tl c4671tr
noncomputable def c4671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4671t⟩
theorem c4671tl_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671tl.values = true := by
  decide +kernel
theorem c4671tr_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671tr.values = true := by
  decide +kernel
theorem c4671t_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4671tl c4671tr (by decide +kernel) c4671tl_closed c4671tr_closed
noncomputable def c4671 : VerifiedNonhalting4 := ⟨c4671M,
  GhostNGram.check_neverHalts c4671M c4671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4671t_closed)⟩
noncomputable def c4672M : Machine 4 := unpackMachine4 3779156477
noncomputable def c4672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3ccf3c3f7032303c0f1c3c4c0c00c0c30c0c40fd
noncomputable def c4672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4672t⟩
theorem c4672t_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672t.values = true := by
  decide +kernel
noncomputable def c4672 : VerifiedNonhalting4 := ⟨c4672M,
  GhostNGram.check_neverHalts c4672M c4672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4672t_closed)⟩
noncomputable def c4673M : Machine 4 := unpackMachine4 5078244477
noncomputable def c4673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf0f3b3f20338cf3ccc80f1c0c8c0c00c03303c330f2
noncomputable def c4673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4673t⟩
theorem c4673t_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673t.values = true := by
  decide +kernel
noncomputable def c4673 : VerifiedNonhalting4 := ⟨c4673M,
  GhostNGram.check_neverHalts c4673M c4673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4673t_closed)⟩
noncomputable def c4674M : Machine 4 := unpackMachine4 5094244477
noncomputable def c4674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf03f8cf303c40303033032
noncomputable def c4674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4674t⟩
theorem c4674t_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674t.values = true := by
  decide +kernel
noncomputable def c4674 : VerifiedNonhalting4 := ⟨c4674M,
  GhostNGram.check_neverHalts c4674M c4674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4674t_closed)⟩
noncomputable def c4675M : Machine 4 := unpackMachine4 8899044477
noncomputable def c4675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cfc3cb3f233cc0f1c0c8c0c00c03303c33332
noncomputable def c4675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4675t⟩
theorem c4675t_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675t.values = true := by
  decide +kernel
noncomputable def c4675 : VerifiedNonhalting4 := ⟨c4675M,
  GhostNGram.check_neverHalts c4675M c4675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4675t_closed)⟩
noncomputable def c4676M : Machine 4 := unpackMachine4 10179060477
noncomputable def c4676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3cf0f3400d03370320cc4c0c00c4cf000c0c303fc00f1
noncomputable def c4676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4676t⟩
theorem c4676t_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676t.values = true := by
  decide +kernel
noncomputable def c4676 : VerifiedNonhalting4 := ⟨c4676M,
  GhostNGram.check_neverHalts c4676M c4676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4676t_closed)⟩
noncomputable def c4677M : Machine 4 := unpackMachine4 10179092477
noncomputable def c4677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf33fcf0f2c0cb332cfc80f13c303313fc00300cc0cf030303cd
noncomputable def c4677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4677t⟩
theorem c4677t_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677t.values = true := by
  decide +kernel
noncomputable def c4677 : VerifiedNonhalting4 := ⟨c4677M,
  GhostNGram.check_neverHalts c4677M c4677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4677t_closed)⟩
noncomputable def c4678M : Machine 4 := unpackMachine4 10179108477
noncomputable def c4678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c4678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f33fcc0f3cccb0f2cfc8cf3
noncomputable def c4678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4678tl c4678tr
noncomputable def c4678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4678t⟩
theorem c4678tl_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678tl.values = true := by
  decide +kernel
theorem c4678tr_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678tr.values = true := by
  decide +kernel
theorem c4678t_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4678tl c4678tr (by decide +kernel) c4678tl_closed c4678tr_closed
noncomputable def c4678 : VerifiedNonhalting4 := ⟨c4678M,
  GhostNGram.check_neverHalts c4678M c4678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4678t_closed)⟩
noncomputable def c4679M : Machine 4 := unpackMachine4 10179140477
noncomputable def c4679t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf300c830f30cff4f0fdfc3f40ffd003c7f03103cc433f0000c3f0300c033f03d
noncomputable def c4679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4679t⟩
theorem c4679t_closed : every (GhostNGram.checkLocal c4679M c4679S 2) c4679t.values = true := by
  decide +kernel
noncomputable def c4679 : VerifiedNonhalting4 := ⟨c4679M,
  GhostNGram.check_neverHalts c4679M c4679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4679t_closed)⟩
noncomputable def c4680M : Machine 4 := unpackMachine4 10179188477
noncomputable def c4680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cfc0c83f233cc33103c4ff000c0cf030303fd
noncomputable def c4680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4680t⟩
theorem c4680t_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680t.values = true := by
  decide +kernel
noncomputable def c4680 : VerifiedNonhalting4 := ⟨c4680M,
  GhostNGram.check_neverHalts c4680M c4680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4680t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4681M : Machine 4 := unpackMachine4 11459044477
noncomputable def c4681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf3f203cc3f3cccb0320cc8f0c00c0c0c03c70f2
noncomputable def c4681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4681t⟩
theorem c4681t_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681t.values = true := by
  decide +kernel
noncomputable def c4681 : VerifiedNonhalting4 := ⟨c4681M,
  GhostNGram.check_neverHalts c4681M c4681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4681t_closed)⟩
noncomputable def c4682M : Machine 4 := unpackMachine4 15343844477
noncomputable def c4682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff30cccf3c3ff0f1c0c8ccc00c0c0c03c703e
noncomputable def c4682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4682t⟩
theorem c4682t_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682t.values = true := by
  decide +kernel
noncomputable def c4682 : VerifiedNonhalting4 := ⟨c4682M,
  GhostNGram.check_neverHalts c4682M c4682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4682t_closed)⟩
noncomputable def c4683M : Machine 4 := unpackMachine4 16579060477
noncomputable def c4683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff33cc3ff33340cdc33703200340f1c3c4c0c00c0c3000c700d
noncomputable def c4683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4683t⟩
theorem c4683t_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683t.values = true := by
  decide +kernel
noncomputable def c4683 : VerifiedNonhalting4 := ⟨c4683M,
  GhostNGram.check_neverHalts c4683M c4683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4683t_closed)⟩
noncomputable def c4684M : Machine 4 := unpackMachine4 16579076477
noncomputable def c4684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0c8cf3c0fc0f1c3c4c0c00c3c3030c4ccd
noncomputable def c4684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4684t⟩
theorem c4684t_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684t.values = true := by
  decide +kernel
noncomputable def c4684 : VerifiedNonhalting4 := ⟨c4684M,
  GhostNGram.check_neverHalts c4684M c4684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4684t_closed)⟩
noncomputable def c4685M : Machine 4 := unpackMachine4 16579116477
noncomputable def c4685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c0cf030cf1
noncomputable def c4685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f33cfcf30cfff3f
noncomputable def c4685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4685tl c4685tr
noncomputable def c4685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4685t⟩
theorem c4685tl_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tl.values = true := by
  decide +kernel
theorem c4685tr_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tr.values = true := by
  decide +kernel
theorem c4685t_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4685tl c4685tr (by decide +kernel) c4685tl_closed c4685tr_closed
noncomputable def c4685 : VerifiedNonhalting4 := ⟨c4685M,
  GhostNGram.check_neverHalts c4685M c4685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4685t_closed)⟩
noncomputable def c4686M : Machine 4 := unpackMachine4 16579132477
noncomputable def c4686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffccfdf3f7c0c00c0c0c03c7032
noncomputable def c4686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4686t⟩
theorem c4686t_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686t.values = true := by
  decide +kernel
noncomputable def c4686 : VerifiedNonhalting4 := ⟨c4686M,
  GhostNGram.check_neverHalts c4686M c4686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4686t_closed)⟩
noncomputable def c4687M : Machine 4 := unpackMachine4 16579140477
noncomputable def c4687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03233cc3ff33f40f1f0f4c0c00c3c30f0c7cfd
noncomputable def c4687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4687t⟩
theorem c4687t_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687t.values = true := by
  decide +kernel
noncomputable def c4687 : VerifiedNonhalting4 := ⟨c4687M,
  GhostNGram.check_neverHalts c4687M c4687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4687t_closed)⟩
noncomputable def c4688M : Machine 4 := unpackMachine4 16579156477
noncomputable def c4688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf3f3cc3fff3f40f133f4c0c00c3c30f0c7032
noncomputable def c4688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4688t⟩
theorem c4688t_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688t.values = true := by
  decide +kernel
noncomputable def c4688 : VerifiedNonhalting4 := ⟨c4688M,
  GhostNGram.check_neverHalts c4688M c4688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4688t_closed)⟩
noncomputable def c4689M : Machine 4 := unpackMachine4 17894244477
noncomputable def c4689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fff03233fbc0c00c0c0c03c7cfe
noncomputable def c4689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4689t⟩
theorem c4689t_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689t.values = true := by
  decide +kernel
noncomputable def c4689 : VerifiedNonhalting4 := ⟨c4689M,
  GhostNGram.check_neverHalts c4689M c4689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4689t_closed)⟩
noncomputable def c4690M : Machine 4 := unpackMachine4 21702244477
noncomputable def c4690tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x268b1daf5d00000000ca0668b0007a349a2676bd0b0a8b0007a342a2c76bd742d49800040c000a76bd0300001daf18000000000602d480000180000a0001030a899daf42c
noncomputable def c4690tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb526001da8d16a00ed7cf44d003b6cf800000ed797000a001da8e934000038245a8000207913435eb9d945a8000e70405435eb9d901500000e0805400edb3e
noncomputable def c4690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56504961) c4690tl c4690tr
noncomputable def c4690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5e03b40038000), (unpackWindows 10 3 5 0x268b151645a96a4e689951344d002a00028000), c4690t⟩
theorem c4690tl_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690tl.values = true := by
  decide +kernel
theorem c4690tr_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690tr.values = true := by
  decide +kernel
theorem c4690t_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56504961) c4690tl c4690tr (by decide +kernel) c4690tl_closed c4690tr_closed
noncomputable def c4690 : VerifiedNonhalting4 := ⟨c4690M,
  GhostNGram.check_neverHalts c4690M c4690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4690t_closed)⟩
noncomputable def c4691M : Machine 4 := unpackMachine4 21708644477
noncomputable def c4691tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa49c0000e0a529000071e0000b68ca040540000382949c0000e080029d6d40c000b15b5030000456d180000000006000001d6d180000a00010300000003281
noncomputable def c4691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94a478c651a9291e3194694a403c651a92900f1946452403c6518054462ba3694a4001e518a8a463192e2a28001e4b8a8a1e3192e015003ae8da9290007946
noncomputable def c4691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187826894622) c4691tll c4691tlr
noncomputable def c4691trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94a403c632e92900f18cb94a4001e2ee92900078bb4524001e2ec000462b697000a001d68d149463194694a518c651a9294631946000003ada5c002c6315a3
noncomputable def c4691trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x541e318d3015118c634e92946318cb452518c632ca8a46318cb452478c632ca8a1e318cb2a2803c632e5291e318cba4a478c632e52946318cb
noncomputable def c4691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187827882187) c4691trl c4691trr
noncomputable def c4691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187858553158) c4691tl c4691tr
noncomputable def c4691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46313c6203c62b69d6d8c5603ac0038000), (unpackWindows 7 3 5 0x5451149525294a402a00028000), c4691t⟩
theorem c4691tll_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tll.values = true := by
  decide +kernel
theorem c4691tlr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tlr.values = true := by
  decide +kernel
theorem c4691tl_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187826894622) c4691tll c4691tlr (by decide +kernel) c4691tll_closed c4691tlr_closed
theorem c4691trl_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trl.values = true := by
  decide +kernel
theorem c4691trr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trr.values = true := by
  decide +kernel
theorem c4691tr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187827882187) c4691trl c4691trr (by decide +kernel) c4691trl_closed c4691trr_closed
theorem c4691t_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187858553158) c4691tl c4691tr (by decide +kernel) c4691tl_closed c4691tr_closed
noncomputable def c4691 : VerifiedNonhalting4 := ⟨c4691M,
  GhostNGram.check_neverHalts c4691M c4691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4691t_closed)⟩
noncomputable def c4692M : Machine 4 := unpackMachine4 21711844477
noncomputable def c4692tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cc0cf30300c33fc3cff03c330c3f0f0fc3c0f0000c0c0f000fc00ff0
noncomputable def c4692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc40ff13cfc7f3f10ffc7ffcc003c43fccfcf300fcc3ff3033f1
noncomputable def c4692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c4692tll c4692tlr
noncomputable def c4692trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f30c3cf003333f3bcfce303ccc3cef0f3bc0cef0038c0ce00f380fce
noncomputable def c4692trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff03fff0fff0ffff00ff00fff003f3cfcff3f3003ff03ff
noncomputable def c4692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c4692trl c4692trr
noncomputable def c4692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4692tl c4692tr
noncomputable def c4692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c4692t⟩
theorem c4692tll_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tll.values = true := by
  decide +kernel
theorem c4692tlr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tlr.values = true := by
  decide +kernel
theorem c4692tl_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c4692tll c4692tlr (by decide +kernel) c4692tll_closed c4692tlr_closed
theorem c4692trl_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692trl.values = true := by
  decide +kernel
theorem c4692trr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692trr.values = true := by
  decide +kernel
theorem c4692tr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c4692trl c4692trr (by decide +kernel) c4692trl_closed c4692trr_closed
theorem c4692t_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4692tl c4692tr (by decide +kernel) c4692tl_closed c4692tr_closed
noncomputable def c4692 : VerifiedNonhalting4 := ⟨c4692M,
  GhostNGram.check_neverHalts c4692M c4692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4692t_closed)⟩
noncomputable def c4693M : Machine 4 := unpackMachine4 21724644477
noncomputable def c4693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc80f10fc70323c30ccc00c03f03030fcc
noncomputable def c4693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcc3b0cec3cb3f2c03b3ce
noncomputable def c4693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4693tl c4693tr
noncomputable def c4693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4693t⟩
theorem c4693tl_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693tl.values = true := by
  decide +kernel
theorem c4693tr_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693tr.values = true := by
  decide +kernel
theorem c4693t_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4693tl c4693tr (by decide +kernel) c4693tl_closed c4693tr_closed
noncomputable def c4693 : VerifiedNonhalting4 := ⟨c4693M,
  GhostNGram.check_neverHalts c4693M c4693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4693t_closed)⟩
noncomputable def c4694M : Machine 4 := unpackMachine4 21727844477
noncomputable def c4694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c80f10fc70323c30ccc00c03f03030fcc
noncomputable def c4694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcf38c33c03b30ec338f33
noncomputable def c4694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4694tl c4694tr
noncomputable def c4694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4694t⟩
theorem c4694tl_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tl.values = true := by
  decide +kernel
theorem c4694tr_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tr.values = true := by
  decide +kernel
theorem c4694t_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4694tl c4694tr (by decide +kernel) c4694tl_closed c4694tr_closed
noncomputable def c4694 : VerifiedNonhalting4 := ⟨c4694M,
  GhostNGram.check_neverHalts c4694M c4694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4694t_closed)⟩
noncomputable def c4695M : Machine 4 := unpackMachine4 21740644477
noncomputable def c4695tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f57800038285de0000e080002da328145e003ce170000000328101500000e08a8b80f3854842003ce170002800040c000000006000001d6d180000a75b5032f0800f385c
noncomputable def c4695tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x842e001e6fef0b80079bf000003ada5c00280075a345ea001e6fe1080007bcebc20001ef38a8b8007aae842e0001e7af0b800079e015003aeed91780007bce
noncomputable def c4695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1201114449822) c4695tl c4695tr
noncomputable def c4695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ada03ac0038000), (unpackWindows 10 3 5 0x2f0bc2172a2e8bd51785e10842002a00028000), c4695t⟩
theorem c4695tl_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695tl.values = true := by
  decide +kernel
theorem c4695tr_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695tr.values = true := by
  decide +kernel
theorem c4695t_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1201114449822) c4695tl c4695tr (by decide +kernel) c4695tl_closed c4695tr_closed
noncomputable def c4695 : VerifiedNonhalting4 := ⟨c4695M,
  GhostNGram.check_neverHalts c4695M c4695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4695t_closed)⟩
noncomputable def c4696M : Machine 4 := unpackMachine4 21743844477
noncomputable def c4696tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf501396d853d404e5b61ef781395342bde04e54d14f78139534015404e5b6005781395342a9e04e54d0002800050c000000006000001e33180000a78cd431ea78139534
noncomputable def c4696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa9cb5ea4057a72d7a9015403eedd000000032810001198ca04af5001bb7453d4006edd0aab0015b742aac04e5b61eab01396d87aac0056dd1ef5001bb74
noncomputable def c4696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127352272600) c4696tll c4696tlr
noncomputable def c4696trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf50009ee653d40027b9805500f1ece7bd49cb5f64055000038255ac0003b58055272d7d92bd49cb5f654f7a72d7a97a9e9cb5ea4af7a72d7a97bde9cb5ea54f5272d7d9
noncomputable def c4696trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7aac00273dd56b0009cf7000a001e2acaae8007dc72aac00273dc00000f199755ba0002a7d56e80004837aac0003bb8aab0007eeeb5ba000120deae8000da7
noncomputable def c4696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127351029478) c4696trl c4696trr
noncomputable def c4696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732198786985) c4696tl c4696tr
noncomputable def c4696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9c9e3301e200240038000), (unpackWindows 15 3 5 0xab59eab15567bdea7bcaf7bd4f2a9e02bdef529ea2bd402a80028000), c4696t⟩
theorem c4696tll_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tll.values = true := by
  decide +kernel
theorem c4696tlr_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tlr.values = true := by
  decide +kernel
theorem c4696tl_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127352272600) c4696tll c4696tlr (by decide +kernel) c4696tll_closed c4696tlr_closed
theorem c4696trl_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696trl.values = true := by
  decide +kernel
theorem c4696trr_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696trr.values = true := by
  decide +kernel
theorem c4696tr_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127351029478) c4696trl c4696trr (by decide +kernel) c4696trl_closed c4696trr_closed
theorem c4696t_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732198786985) c4696tl c4696tr (by decide +kernel) c4696tl_closed c4696tr_closed
noncomputable def c4696 : VerifiedNonhalting4 := ⟨c4696M,
  GhostNGram.check_neverHalts c4696M c4696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4696t_closed)⟩
noncomputable def c4697M : Machine 4 := unpackMachine4 21753444477
noncomputable def c4697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13f33fcc33c4cccf330c0c00c03f0f0303cc
noncomputable def c4697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fff0fe0ffb03effc703203fb3fe
noncomputable def c4697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4697tl c4697tr
noncomputable def c4697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4697t⟩
theorem c4697tl_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tl.values = true := by
  decide +kernel
theorem c4697tr_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tr.values = true := by
  decide +kernel
theorem c4697t_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4697tl c4697tr (by decide +kernel) c4697tl_closed c4697tr_closed
noncomputable def c4697 : VerifiedNonhalting4 := ⟨c4697M,
  GhostNGram.check_neverHalts c4697M c4697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4697t_closed)⟩
noncomputable def c4698M : Machine 4 := unpackMachine4 21756644477
noncomputable def c4698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcff8cf3c0f8cf23fcb0fe0fc4fcc03c4c0c00c03f03333032
noncomputable def c4698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4698t⟩
theorem c4698t_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698t.values = true := by
  decide +kernel
noncomputable def c4698 : VerifiedNonhalting4 := ⟨c4698M,
  GhostNGram.check_neverHalts c4698M c4698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4698t_closed)⟩
noncomputable def c4699M : Machine 4 := unpackMachine4 21759844477
noncomputable def c4699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ffcffb03ec3f8cf30fc4fcc03c4c0c00c03f03333032
noncomputable def c4699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4699t⟩
theorem c4699t_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699t.values = true := by
  decide +kernel
noncomputable def c4699 : VerifiedNonhalting4 := ⟨c4699M,
  GhostNGram.check_neverHalts c4699M c4699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4699t_closed)⟩
noncomputable def c4700M : Machine 4 := unpackMachine4 22982244477
noncomputable def c4700tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2da8b8ae51292a00eb9442da803ae51292a2e2b9442da80001c7000280ebb3400000000600002800040ca4a80001c70002ae2bb34
noncomputable def c4700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb52475c68bad490007a2e016c001e8ba5491d71a2e951c0000e0ad470000382000075b4a04000456d28101500000e0a5490007a2e
noncomputable def c4700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4700tll c4700tlr
noncomputable def c4700trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2da875c572e92a00075bb2da8001d6ee92a1d715cb000003ada5c0002e2b697952515c68bad494571a2e016d15c68b800280075a3
noncomputable def c4700trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c5715dbb524b8ae34c05b2e2b8d3000a75c576c05b00eb8d32da915c572e54900eb8d3b52403ae34e5492e2b8d3
noncomputable def c4700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828845651403) c4700trl c4700trr
noncomputable def c4700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24458500654) c4700tl c4700tr
noncomputable def c4700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b89d715c5603ac0038000), (unpackWindows 7 3 5 0x2d8b6a5254b5252a480028000), c4700t⟩
theorem c4700tll_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tll.values = true := by
  decide +kernel
theorem c4700tlr_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tlr.values = true := by
  decide +kernel
theorem c4700tl_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4700tll c4700tlr (by decide +kernel) c4700tll_closed c4700tlr_closed
theorem c4700trl_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700trl.values = true := by
  decide +kernel
theorem c4700trr_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700trr.values = true := by
  decide +kernel
theorem c4700tr_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828845651403) c4700trl c4700trr (by decide +kernel) c4700trl_closed c4700trr_closed
theorem c4700t_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24458500654) c4700tl c4700tr (by decide +kernel) c4700tl_closed c4700tr_closed
noncomputable def c4700 : VerifiedNonhalting4 := ⟨c4700M,
  GhostNGram.check_neverHalts c4700M c4700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4700t_closed)⟩
noncomputable def c4701M : Machine 4 := unpackMachine4 22988644477
noncomputable def c4701tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2927000038294a40001c78000456d28101500000e0a5270000382000b18ae8d0000000328100000000600002800040c000a03ae8d00001d6d281
noncomputable def c4701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29291e319462d2478c651a92900f19462d2403c651a5291e3194694a4001e51a92900079460168001e4b805a1e3192e016918c64ba52900f1946
noncomputable def c4701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775510034206) c4701tll c4701tlr
noncomputable def c4701trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x292900f18cb2d2403c632e92900078bb2d24001e2ee52900f18cb000118ada5c00280075a3a4a518c6518b494631946000003ada5e52900078bb
noncomputable def c4701trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb18c574cb4946318cb016918c632c0029e315d3016878c632e52946318cb94a478c632e9291e318cb2d2478c632e92946318cb
noncomputable def c4701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24160180427) c4701trl c4701trr
noncomputable def c4701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553700096326) c4701tl c4701tr
noncomputable def c4701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118c4f1880f18c5603ac0038000), (unpackWindows 6 3 5 0x5a1692a4a529480028000), c4701t⟩
theorem c4701tll_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tll.values = true := by
  decide +kernel
theorem c4701tlr_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tlr.values = true := by
  decide +kernel
theorem c4701tl_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775510034206) c4701tll c4701tlr (by decide +kernel) c4701tll_closed c4701tlr_closed
theorem c4701trl_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701trl.values = true := by
  decide +kernel
theorem c4701trr_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701trr.values = true := by
  decide +kernel
theorem c4701tr_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24160180427) c4701trl c4701trr (by decide +kernel) c4701trl_closed c4701trr_closed
theorem c4701t_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553700096326) c4701tl c4701tr (by decide +kernel) c4701tl_closed c4701tr_closed
noncomputable def c4701 : VerifiedNonhalting4 := ⟨c4701M,
  GhostNGram.check_neverHalts c4701M c4701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4701t_closed)⟩
noncomputable def c4702M : Machine 4 := unpackMachine4 22991844477
noncomputable def c4702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc400f1303c7c0f10cf30f3cc000c0300ccc033f3cc
noncomputable def c4702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fff0fff30f3c00fc03ff3033bc0ce3ffc7fff1300c830f3
noncomputable def c4702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c4702tl c4702tr
noncomputable def c4702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4702t⟩
theorem c4702tl_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tl.values = true := by
  decide +kernel
theorem c4702tr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tr.values = true := by
  decide +kernel
theorem c4702t_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c4702tl c4702tr (by decide +kernel) c4702tl_closed c4702tr_closed
noncomputable def c4702 : VerifiedNonhalting4 := ⟨c4702M,
  GhostNGram.check_neverHalts c4702M c4702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4702t_closed)⟩
noncomputable def c4703M : Machine 4 := unpackMachine4 23004644477
noncomputable def c4703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc83f1c0c8c323330fcc00c0c0c3c300f1
noncomputable def c4703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcc3b0cec3cb3f2c03b3ce
noncomputable def c4703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4703tl c4703tr
noncomputable def c4703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4703t⟩
theorem c4703tl_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703tl.values = true := by
  decide +kernel
theorem c4703tr_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703tr.values = true := by
  decide +kernel
theorem c4703t_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4703tl c4703tr (by decide +kernel) c4703tl_closed c4703tr_closed
noncomputable def c4703 : VerifiedNonhalting4 := ⟨c4703M,
  GhostNGram.check_neverHalts c4703M c4703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4703t_closed)⟩
noncomputable def c4704M : Machine 4 := unpackMachine4 23007844477
noncomputable def c4704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c83f1c0cb3323330fcc00c0c0c3c300f1
noncomputable def c4704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcf38c33c03b30ec338f33
noncomputable def c4704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4704tl c4704tr
noncomputable def c4704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4704t⟩
theorem c4704tl_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704tl.values = true := by
  decide +kernel
theorem c4704tr_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704tr.values = true := by
  decide +kernel
theorem c4704t_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4704tl c4704tr (by decide +kernel) c4704tl_closed c4704tr_closed
noncomputable def c4704 : VerifiedNonhalting4 := ⟨c4704M,
  GhostNGram.check_neverHalts c4704M c4704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4704t_closed)⟩
noncomputable def c4705M : Machine 4 := unpackMachine4 23014244477
noncomputable def c4705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc400f103fc43ff10cf30f3cc000c0300ccc033f3cc
noncomputable def c4705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ffcc3cc03ff30fffc0fefffc4c032303f830f3
noncomputable def c4705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4705tl c4705tr
noncomputable def c4705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4705t⟩
theorem c4705tl_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705tl.values = true := by
  decide +kernel
theorem c4705tr_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705tr.values = true := by
  decide +kernel
theorem c4705t_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4705tl c4705tr (by decide +kernel) c4705tl_closed c4705tr_closed
noncomputable def c4705 : VerifiedNonhalting4 := ⟨c4705M,
  GhostNGram.check_neverHalts c4705M c4705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4705t_closed)⟩
noncomputable def c4706M : Machine 4 := unpackMachine4 23036644477
noncomputable def c4706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3ffc3f8ff2c0fb3fec0c80f10fc4ccc00c0c0c3f30cf2
noncomputable def c4706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4706t⟩
theorem c4706t_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706t.values = true := by
  decide +kernel
noncomputable def c4706 : VerifiedNonhalting4 := ⟨c4706M,
  GhostNGram.check_neverHalts c4706M c4706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4706t_closed)⟩
noncomputable def c4707M : Machine 4 := unpackMachine4 23039844477
noncomputable def c4707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30fff3fec0fb0fe33cc0f10fc4ccc00c0c0c3f33032
noncomputable def c4707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4707t⟩
theorem c4707t_closed : every (GhostNGram.checkLocal c4707M c4707S 1) c4707t.values = true := by
  decide +kernel
noncomputable def c4707 : VerifiedNonhalting4 := ⟨c4707M,
  GhostNGram.check_neverHalts c4707M c4707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4707t_closed)⟩
noncomputable def c4708M : Machine 4 := unpackMachine4 24259044477
noncomputable def c4708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf30fcf03200c0c0c03c43f2
noncomputable def c4708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4708t⟩
theorem c4708t_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708t.values = true := by
  decide +kernel
noncomputable def c4708 : VerifiedNonhalting4 := ⟨c4708M,
  GhostNGram.check_neverHalts c4708M c4708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4708t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
