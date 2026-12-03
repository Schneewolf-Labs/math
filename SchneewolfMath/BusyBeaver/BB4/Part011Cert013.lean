import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c378M : Machine 4 := unpackMachine4 9153889487
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd262015f0a0044b7128b400097c36a9131d5f0daa42262015f0a000000577100008dc36a900448000100000000004022a3800010000018935c4131d370daa4
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13150002b9d0008000ae940000002201000126b88040000aee2018e92000a370898e24dc6801137c4a2d23a4df128b40112000a373498e24dc68
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2449397065908) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2624d4ba0008015d2e931d5f126d54c540000e08002000048a0008dc49b5531d37126d58e9326e1b140448af86c58e922be1b140025f126d5
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8988af8d4bd2622be352e3aa8af8937226326e352f498c9b8d4b012b26e24de3aac9b89374c74015d388898800050bd262000142c04a8af8937
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313557763298) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18465130181) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x15f126e002bdf126e2589340010000), (unpackWindows 8 3 5 0x4c75a4c4898a62a8e9202240020000), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2449397065908) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313557763298) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18465130181) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 11713889487
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4a381b7205855e8e06dc816004a309b7205828954009b70a000007206dc4855e8c26dc816000046dc3592425529b70d6490010900000200000000000080152870000020000000009b404042550026dc28
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x42426dc3555528909b70d550000206dc1004954a00009b1d0001000026c94a2557206dc78000000002100552896dc8156c54a24000255b001096dc8156c10955c81b71e0000009b40401
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1138166371692) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x425500000a0b289540000282c00047206c97200010009b2508954a0026c97225529c81b25c800040000090a00049b7168ce8955e6dc81b8d54a2606dc355400126dc81b8d2552800001c08955e6dc5a33a
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1095606dc2a0ca25581b70a8325529b716399c425509b70a832895426dc2a0c011981b7163754a6606dc58dc011909b7163710955c58e78aca25571639e2b54a6426dc58dc00046dc58e67
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1902350867) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1140342590805) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x6dc8206dc09b71c81b0026db716000080000), (unpackWindows 9 3 6 0x955e28954425500048954a54a240109000100000), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1138166371692) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1902350867) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1140342590805) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 14273889487
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4303c033f000c0000003000cc000f0c0
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc00f23c00c0032000f7c03d0ccf7c032
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 16833889487
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x403013f3f00cfc0f3f3fcfc0c0f0f0c0fc303300000000300000303f03c
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ffc00ff0f23c00c333f003c80032f00c8f33df00f4333dfccf4f0f2
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 20673889487
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4303c033f000c0000003000cc000f0c0
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc00f23c00c0032000f7c03d0ccf7c032
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 21953889487
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2262015f0a00025f0daa400098db6a900026f6daa4000189b5c400006e6d710000000004022a38000100011200004000000057710
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x448af86c500002bb88053150002b9d0008000ae94000000220101138dce2d0044ef738b40112000a3700004dae201
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18487523508) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26e6d4ba4c540000e08002000048a000989b52e800263736d501138dedb14044ef7b6c500097c4db540026f736d5
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x898ef7bdcf22622be373c898df1bdcf22638def73c04ae37b9b72262000142c04a8af89b7012b7c6e6dc04aef7b9b7
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537228474) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18487555781) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdef78deef8d8af800afbdcf1b9df13dcdb89b40010000), (unpackWindows 5 3 5 0x11314c5402240020000), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18487523508) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537228474) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18487555781) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 257889487
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c07303c000070001c0303c0c000000300000300303c
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0033c00fc0f20000f0003000c800f23cc04003dc00f700f2
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 385889487
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03d00c80f230f00010000c000300301
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 3009889487
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303013000403010000700fc303f30001cc0f0c0c00c0f000c0000003000c030000fc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f300f303c800f2c03c8f003000c8303dcc0f4003d0cc073301c00f70032
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 4289889487
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf73013c07001c3f00010c04f3c3300c3c03000003000f00c3000fc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ff30cc0ff00c0f2c3cbf030cc8032c0cb33d30f433d3cf7332
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 17089889487
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc0330fc03200f4c3df0f7c32
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 517089487
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330130043010004c3c3cf3001c300f000300c000003000cc00cc0
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0330380f2c3c8f0e0cc8032c0c833d00f703dccf7332
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 520289487
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13c040c10c04001c00730130f30c03300f000000c000300f3c
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc33c38c0e0c3bc03c3c833203cb33dc0f433d00c800e
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 523489487
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0403d0c04001c00730130f30c03300f000000c000300f3c
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30cf0ec3c8c0ef00c332ccc80320cf733dc0c80f2
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 533089487
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03003803203c8c0e0c04c3c00040c00000c0000f003d
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 536289487
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00c03d00c80f230f00010000c000300301
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 539489487
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0300c80f200380010c040c00000c0030f003d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 558689487
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00c03d00c80f230f00010000c000300301
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 3137889487
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc07030100007000130004c0c00c0f000c0000003000c0303303c
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300fc03c8c0f23c00c0032c00c8003d0cc073301c00f400f2
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 4417889487
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0403d0c04001c00730130f30c03300f000000c000300f3c
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff03c3cbc03f30c332ccc80320cf733dc0c80f2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 17217889487
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc0330fc03200f4c3df0f7c32
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 22337889487
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd3ff00010c04c3c33f00c00000c000f003fc
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3f2f00c0320ff4ffd03c8c3f
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 3265889487
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30001f000730fccc0f030fc0000700c0f0303f00000000300000300303c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333c03f00f2c00c800f2f03cb003d3c0f4f301c0c07c301000f40032
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 4545889487
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c0730133f3cfcfcf00fcc3f0001
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ff0cff33ccc80f2c3cbcf3
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 17345889487
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc3330fc03200f4c3df0f7c32
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
