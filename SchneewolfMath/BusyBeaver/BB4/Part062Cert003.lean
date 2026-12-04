import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c377M : Machine 4 := unpackMachine4 2095365387
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf33300c03330ccc3003c0000300003033c0
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c43313cc7f3100c4c31cf30fccff33c31
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfefff8ff2ffcbc3ef0c8cf23fc7ff130cbcf2
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccffccfc0ff0cc3333ccc30f
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 3375365387
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c40f1c3c7ccc00c70cc00000cc3333031
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ffccc30fcc3c333cccfc3ef0c8c3ef0ccf33
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 8495365387
noncomputable def c379tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x35794d8cf49e6170d5e534f3d27985c35794d78f49e617000093401d27985c00000949e62348d0935795851c8d23435794d1cf49e6170000001279851c2400000069278b4850000002349e2d21424d5c9000007485000000000000020000000071a49e080000000188d27820000000000000b4850000025851c69234
noncomputable def c379tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x24d5d279851c9494d5d17988cf4a1253574547233d28494d5d13d278f4a12535745c8cf3d28494d5d11d278f4a12535746349e3d28494d5d149e3cf4a12535745e3cf3d28494d5d18cf3cf4a1253574473cf3d28494d5d10001cf4a1253574401cf3d28494d5d13cf3cf4a1253574588cf3d284
noncomputable def c379tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 162025714456668) c379tlll c379tllr
noncomputable def c379tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x253574401cf4a17900000949e61435c653574400074a17994d5d13d27988544935795851c8cd4994d5d11d27988546535746349e6215124d5e561471a3524000025a49e2cd490000098d278b3524000002349e085010000000000021404000001a49e0850100000900000b352493579527988cd49
noncomputable def c379tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x935c6927972e00000572349e2c2800093400000172e00000571a49e2c28d5c9140000007020000050000002c2800001588d278b0a94d5d17988d285e653574588cf4a17994d5d17233d285e653574633cf4a17994d5d13cf3d285e6535745e3cf4a17994d5d149e3d285e653574547234a179
noncomputable def c379tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2681177002483163513) c379tlrl c379tlrr
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 663562139310490881) c379tll c379tlr
noncomputable def c379trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x35746151c8cf3d28d5d186349e3cf4a3574617988cf3d28d5d184749e3cf4a3574616233cf3d28d5d185c8cf3cf4a3574613d278f3d28d5d18633cf3cf4a3574613cf3cf3d28d5d185e3cf3cf4a3574610073cf3d28000935c8d27972e3574610000073d28d5d18400073cf4a3574611cf3cf3d28d5d185278f3cf4a
noncomputable def c379trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xd5e536349e6178e35794d1d27985e38d5e534f49e6178e35746172349e3d88d5d18633d278f6235746162349e3d88d5e535e6147236a3574613cf49e3d88d5d18401d278f623574611cf49e3d88000934f49e623523574616147233d28000934749e6235200024d8d27988d48d5d185e3d278f62
noncomputable def c379trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 962952637832548170) c379trll c379trlr
noncomputable def c379trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1794d5e33cf49e475e53573cf3d2791d794d5de3cf49e475e53570073d2791c935794f49e614370000098d279850dd794d5c73cf49e470000007988d2789c024d5c000749e2700000051c692789c000001278b48903009357000000240c000000000b4890300000079851c240c000024749e61437
noncomputable def c379trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x24d5d472349e970093577988d295ec024d5d47234a57b5e535749e61445cd794d5d88d2791635e535772349e458c024d5d471a4a57b5e535778f49e458d794d5c73d2791635e53573cf49e458c000935e61471a5f5e53576233d2791d794d5dc8cf49e475e535700749e458d794d5e33d279163
noncomputable def c379trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1699218059374665287) c379trrl c379trrr
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 963299035127945102) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 162008534587182) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 47 4 6 0x61472349e62372349e62349e71a49e8cf49e78f49e3cf49e1cf49e00749e79851c61471a8d27983d27981d279849e61451c8d27988d251c6927233d26233d249e3d28cf3d278f3d23cf3d21cf3d20073d20001d251c8cf7988cf8d278f3d278f1d278f7233cf6233cf49e3cf8cf3cf78f3cf3cf3cf1cf3cf0073cf0001cf8d278b69278b00000b000007000000), (unpackWindows 9 4 6 0x24d5e55e535700935794d5d135794d00024d24d5c9000009000000), c379t⟩
theorem c379tlll_closed : every (GhostNGram.checkLocal c379M c379S 3) c379tlll.values = true := by
  decide +kernel
theorem c379tllr_closed : every (GhostNGram.checkLocal c379M c379S 3) c379tllr.values = true := by
  decide +kernel
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 3) c379tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 162025714456668) c379tlll c379tllr (by decide +kernel) c379tlll_closed c379tllr_closed
theorem c379tlrl_closed : every (GhostNGram.checkLocal c379M c379S 3) c379tlrl.values = true := by
  decide +kernel
theorem c379tlrr_closed : every (GhostNGram.checkLocal c379M c379S 3) c379tlrr.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 3) c379tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2681177002483163513) c379tlrl c379tlrr (by decide +kernel) c379tlrl_closed c379tlrr_closed
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 3) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 663562139310490881) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trll_closed : every (GhostNGram.checkLocal c379M c379S 3) c379trll.values = true := by
  decide +kernel
theorem c379trlr_closed : every (GhostNGram.checkLocal c379M c379S 3) c379trlr.values = true := by
  decide +kernel
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 3) c379trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 962952637832548170) c379trll c379trlr (by decide +kernel) c379trll_closed c379trlr_closed
theorem c379trrl_closed : every (GhostNGram.checkLocal c379M c379S 3) c379trrl.values = true := by
  decide +kernel
theorem c379trrr_closed : every (GhostNGram.checkLocal c379M c379S 3) c379trrr.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 3) c379trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1699218059374665287) c379trrl c379trrr (by decide +kernel) c379trrl_closed c379trrr_closed
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 3) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 963299035127945102) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 3) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 162008534587182) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 11055365387
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c8f03e3c3c7f0f10c0c80031fc0c4f0cc0000000ccfc33030f1
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f3cccff3330cc3ff03300cccfc3e030f83c3eff0f83333
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 12335365387
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d520000a04004dbaf86c00138b761b0004bdef86c00000000401b5480078140000002e050004f5ef86c
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25a0002abaa928000382000a0001628004dbb0de10012002db04004bdf0de10013d7c3784004e2d2de1
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c381tll c381tlr
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x25a7862d5c00062d2c2700130c5a4dc00075f0c274b6a03c309c0003df0c2700016ec309c0007618483000005c120c0003e1848302770c5bb2809df5ef7c202776ebdf0809de2dd7c24b6a000120c0005a58483
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42343528386) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x316e9e18862d8b4add875f07be003c2dd7f5ef7bde002c0038000), (unpackWindows 5 3 5 0x25b5025adaa40048000), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42343528386) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 16175365387
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc33f0cbc3e0ccfcf1f0c4cf1f3300000330ccc00c4c32
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 17455365387
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf23fc7c3133c4c32ff303cc3f30ccc00000ccf330031
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffffef0cfc3e3fcbff2f3f8333
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 23855365387
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032fc0c430f10c0cbf0cc0000000cc3c3300031
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00ccc333f3ccfffcfe033f83cfe3f3fbf033
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 4661765387
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40310cc4cf133303cc00003c00330fcc
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fbffe0cccff203c8cf20fcbc3e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 8501765387
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3cf32f0fbf3e00c4cf100000cc3330c32
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 9781765387
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3cf32f0fbf3e00c4cf100000cc3330c32
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 11061765387
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40310cc4cf133303cc00000c00330fcc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff83333fcbc3e30c8f3233cbf3e
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 21301765387
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40310cc4cf133303cc00000c00330fcc
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fbffe0ccfc3e3cc8cf23fcbf3e
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 22581765387
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33f3cf8c3ef0fbf3e30c80f133c4ccc00000cc00c4f32
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 23861765387
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40310cc4cf133303cc00003c00330fcc
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff83333fcbc3e3cc80f233cbf3e
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 824981387
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfc3ef334c320ccf00d33c7cf100c400003330ccc0c4ccd
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 824989387
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330cb03ef0f8cf100000cc00c4ccd
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 825021387
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e0cccc323ccbc3e33c430d00000cc00c4ccd
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 825029387
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd33c4ff103340310cc40cc00000c00f300f1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83333cfbf3ef3f8c3ef0f8cf20cc8f323fc833e
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 825069387
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc32f0f8cf100000cc00c4cfd
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 825093387
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0ccfc3e3ff4c32f3f8cf13fc43cc00000cc00c4cfd
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 825101387
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccffefff8cfe30cbc3ef3f83fd3fc4cfd33c400003300310fc4ffd
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 825109387
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4cf10fc4ff10f3003100003c00330331
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0ccfcfe0ff8ffe3fcbc3e30c8cf20fc8cfe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 828165387
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cc4cf13fc43cc00003c00330031
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330ff8ffefff8cfe0fc8ff2f0fbcfe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 8511365387
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc323cc4cf13fc4fcc00c40cc000030c3330c31
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc3330c3ff3ef3fbff2fccbcf2f0fbffe
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 21311365387
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef0fbcfe0ccccf13fc43cc00000cc00c4c32
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 3458565387
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f03ff33ccccf3333cf03130cb0cc00000cc00c4333
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 4738597387
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc370310c3730d03330cc0000cc0f300031
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f0f333cfcf33ccff3330c8333cccc0f3
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 4738613387
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x2515cd81c3cb8180000945c3e0560600002513cb81c697094573400001e060000251000007818000000001e071a2400000081581c689000000000002d2140000000000000800000001c3e0702000000003e070b485000094401e071a5c
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x251600000007020000050000002c28000024000781c450000093e0560711515cd6000000070200000081c3e0709402515c000781c350000092e070f81e00000000000085010000003e0702140402515dc3cb81c35
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2506143031416) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x94573400000181f00025100000060bc000002070b489030000001e071a240c000001581c689034573581e070f2e0915cd60b81c3cb8200025e00781c3da8000978f2e070f6a00945881c3e055c8000000000b48903
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x2515c00001cd8300945770f815360c00002605607116b0002510001e05dcc000944f815817730000093e070b452c945736070f818570000091e071a791c000024b81c69e4700000900000b452c00002401e07116b
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 163123898554415) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1495689267978) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 6 0x3e056081c3e070f2e00001e081581c70f81c3cb81c00781c70f8152e070f1e070f3e070b81c3cb00000b000007000000), (unpackWindows 5 4 6 0x94570002512515cd000009000000), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 3) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 3) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 3) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2506143031416) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 3) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 3) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 3) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 163123898554415) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 3) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1495689267978) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 4738621387
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032f30c83f0d03034330df00c8ffc000330fcc000000f0c03cf000031
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30f3fc3cf00f0c3cc3cf33f03fc3f2f3fcbc0f2f0ccbcf32f33c80333
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 4738653387
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03cc32fcf70320ccc0310cf7cc00000cc00330f3d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 4738677387
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc0f0ccf03230c8cf33cf40310cf7cc00000cc00333f3d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 4738693387
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c800310ccf43f3d3ff0000cc00000f0c03cf000ccc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3cf33c03cf30ff3fc80333f03cbccf2f0fc830f3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 8578565387
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccccf3003c0310000c0c0330c32
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 9858581387
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33f03703130370cc00000cc00c4c32
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 9858661387
noncomputable def c412tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313cf303fcc3ff300ccc0000000cc3c33033cc
noncomputable def c412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30320c0f40c3d0f0f43f31030c433313ccc4ff31
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c412tll c412tlr
noncomputable def c412trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff2ff3c8f3f2fcfcbf0f20ccc83f323c3c8fcf2
noncomputable def c412trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f3cc3c0f0f0fc3cf00f00ccc30f30f3cc330f
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c412t⟩
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  decide +kernel
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 11141765387
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8f3100c8c313f300310cc4ccccf000cc0300000c003300c3003cc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f33ccff30c3cf0effc8c0ef3c8f32fcc8cf23fc8333
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 11144965387
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33303b03130cb0cc00000cc00c7c0e
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 11157765387
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40cc0f30c0c00000c00033c0c
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038cf200c8c323cc8ff2
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c415tll c415tlr
noncomputable def c415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc33fc3803330cc333
noncomputable def c415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cc0f3fcfff3003fc0f
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415trl.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415trr.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 11164165387
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c803230c8f320f3003100000c00330331
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf30038c0e3c38ff3
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 11167365387
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c803230c8f320f3003100000c00330331
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf33ccff33038f0e0ccc00f
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 11176965387
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22810272d6b61f000eb5ad87c4f66d6b61f009c9dad87c003a76b61f3bfab5ad87c4f6676b61f009e800787c003a03b61f0000000b8140000000040000043471000001a3ae053bfa9dad87c
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c34758a0000d868e08002800058a003ad6c3fa7bfab5b0fe90272d6c3fa53df8000382003a76c3fa7bfa9db0fe9027276c3fa400e80f0fe9027a0003f6409ec347fd94f6676c3fa53d9b5b0fe9
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 109978241) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3f5fb5ad6c2077e76b5b0bb3fb5ad6c2fd7e76b5b081df80ed6c2ecfe76b5b0939f9dad6c2fd7e03b5b081df80076c2ecfe03b5b080048016ebe0000786ba98000361aea60013a3dbaf939f80ed6c2
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35b0d77001203c35dc0001db0d774f7ed6c355c004e8eb7c3027ad6c353c004b5b0d67025f0d1ecbc0001d70483025e0002cbc09eb61a9fe077ed6b5b08004b61acf6000005c120c004800b7c3
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1348541798082) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1365722114718) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6c34d6c0ed800f06b5a76b4076e8eb00170d1c0038000), (unpackWindows 8 3 5 0x4f7e04f400e8139efea9ecc0048000), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 109978241) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1348541798082) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1365722114718) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 11180165387
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c320cc4032f0c83cc3f300cc00000c03330031
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3c30f3fcfc0ffc3cf3e0ccfff2f3c8ff230f8cf3
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 11189765387
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333ccc3200000cc00c4c3e
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 11196165387
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c323cc8cf20f3003100003c00330331
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf330f8f3e03f8ff3
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 11199365387
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c320cc8f320f3003100000c00330331
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f033fccf33ccff330f8f3e0ccfc0f
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 14978581387
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccfc0dc0c4c0dc330000f0000cc00c4c32
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 16261765387
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c31f0c4ccc00030000333ccc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc33330cbc32f038cf3
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 16264965387
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f0c4cf1f3c7ccc00c70cc00000cc3333031
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33ffccccf30ccf3333ccfcf3
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 16271365387
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32f03bcf1f0c4cf130cbccc00c70cc00000cc3333031
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc33330cfc33cccccf3
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 16277765387
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403130c7c310330ccc0000c0cf033ccc
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cc03ff0cbc0e0cccc3f
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 16287365387
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4cf1f3c7ccc00000cc3330031
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff03833333cfc3f
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 16296965387
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c7ccc00000cc3330031
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3f0cbc3e0ccfc3f
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 16300165387
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c7ccc00000cc3330031
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3f0cbc3e0ccfc3f
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 16303365387
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4cf1f3c7ccc00000cc3330031
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3f0fbc330ccfc3f
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 16309765387
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c7ccc00000cc3330031
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3f0cbc3e0ccfc3f
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 17564165387
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00000c00333ccc
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc320cc403230c8f32
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3bf0ef33bc0effc800e3038f0e
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f33ccff3f0fcf3f
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
