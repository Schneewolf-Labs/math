import SchneewolfMath.BusyBeaver.BB4Partition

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
