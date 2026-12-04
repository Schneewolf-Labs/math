import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c940M : Machine 4 := unpackMachine4 21799853577
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x328100015734a06f193aaeab40164eabaad17193aaeab401520000a040591aaeab45c646abaad17190006ab4000000006000590006ab4bc64001aad2f191aaeab4
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5bd5d58b9000b5736575715d5d58b9bc5603562e405b80d58b9bc5757562e62b8d5cd92d2de357364b62b880cd92dbc56000226400280cd9252de203364b571580d58b9
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319329433) c940tll c940tlr
noncomputable def c940trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb7880065d68ae26ab9758b78d5d574a000b5755d2a2b8d5d574a8ae2001975800280d574a8ae20355d280029aaebb68ae20000c08002800048e000aeabaed8b7880d574a
noncomputable def c940trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f15baae6c7016eeab9b1c05b9aae6c75c566ab9b1ef159aae6c75c56eab9b1c0003aae6975c560019b1c05480066978ae2eab9758b78baae5d600006ab9a5ef1580066c7
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788288693718) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562434) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aea80d5755c6ab80030000), (unpackWindows 8 3 5 0x16e5bc62b8de2b5c5602a40028000), c940t⟩
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tll.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlr.values = true := by
  decide +kernel
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319329433) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940trl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trl.values = true := by
  decide +kernel
theorem c940trr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trr.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788288693718) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562434) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 21799909217
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337f0f10c334f0cd003c430f1000c0f031fc0c4f0f1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3ccfbf33e3c0fc033e0c0f8f03efc0f8333e
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 21799917217
noncomputable def c942tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b66032db0400280cb8250166032db040002e0b2810000000060005480002810000000ca066d98000799
noncomputable def c942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6cde0000c09b36ae0b84d2a4a0000c08002ae0b84d9b66b82db04b3680cb84d6cda032e134b36ae0b84d
noncomputable def c942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24073254593) c942tll c942tlr
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9b6600196fc059c1705b79b6705c16dc05999705b7000065c165c00041705979b6665c16ddb36c1709ae000b05c26b8b36c1709ae2cda65c26b8b3680069ae6cda001a6b800299709ae6cda65c26b80548006597
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x20b819705c16032c0030000), (unpackWindows 7 3 5 0x136cc059b66d2cda02a40028000), c942t⟩
theorem c942tll_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tll.values = true := by
  decide +kernel
theorem c942tlr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tlr.values = true := by
  decide +kernel
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24073254593) c942tll c942tlr (by decide +kernel) c942tll_closed c942tlr_closed
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 21799989217
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fc303e00ff830fd000c0f031003c7f002
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 22183997217
noncomputable def c944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c43f1ffc7f3100c0330f0c40f1
noncomputable def c944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2fff7c02fc083fd03f4cfdf3f4ffd
noncomputable def c944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c944tll c944tlr
noncomputable def c944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fcf3ffcffcff
noncomputable def c944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c944trl c944trr
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944tll_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tll.values = true := by
  decide +kernel
theorem c944tlr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tlr.values = true := by
  decide +kernel
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c944tll c944tlr (by decide +kernel) c944tll_closed c944tlr_closed
theorem c944trl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944trl.values = true := by
  decide +kernel
theorem c944trr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944trr.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c944trl c944trr (by decide +kernel) c944trl_closed c944trr_closed
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 22823997217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff43f1f0f7c3100c03f003c40fd
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f30f8cfe3ffbc3f
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 23079853217
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fe30fbc3e33fbc0df3c4c0d03c4030c0c3c3133c7c02
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 23079861217
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x239880003022a4a0000c0a7688000302001666bad540bb00cd8b9b2ec03362e576599aeb550166001acd633b0000899b472000226400000032810000000060005480002812cec0002266d198006b35
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa66bab3d76899aeacf8cec0019b1c05480066972cec0019b1ed1c80066c7b4660335d6acbb35d55c601660335d697688006cb60000d75565800280cd9a602ecd75571976880cd9e6
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x335c03340030000), (unpackWindows 13 3 5 0x5a398cec59dacbb0176b46602cd768aecb001602a40028000), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 23143877217
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc00cc3f33f80fec3fbcfef008c0df0340f100c3c31c3c4c3e
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 23463877217
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037f3103c7cf13cc3f3000c0c30f0c3c31
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2f00bf020308ccd3c37f0d0337ccd
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333fbcfec00ff3e30fbc3e3cf80fe
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3fc30c03fc0ffc3f
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 24103877217
noncomputable def c950tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff13037cf1fcc40f10fc4ff0ffc0cf000c00f0f3c3c31
noncomputable def c950tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3083c2fc080c23308fcdff37ccd3c37f0d0f37c02
noncomputable def c950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c950tll c950tlr
noncomputable def c950trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333cccfffef3f8ffec0cff3e03fbc3eff08c3e3cf8cfe
noncomputable def c950trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fffcfc0ffc3fc33fccfcc3fcfcf03ff0fcf3f
noncomputable def c950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c950trl c950trr
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950tll_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tll.values = true := by
  decide +kernel
theorem c950tlr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tlr.values = true := by
  decide +kernel
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c950tll c950tlr (by decide +kernel) c950tll_closed c950tlr_closed
theorem c950trl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950trl.values = true := by
  decide +kernel
theorem c950trr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950trr.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c950trl c950trr (by decide +kernel) c950trl_closed c950trr_closed
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 23079893237
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4c0c00c30300033c0c
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30ffc3ef037c0230f80fe
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 23079893337
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbc0230f8cfe3037c3103c4c0c00c000cf033c0d
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 23079893357
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fff0020c0f830fe003c4000d000c0300c3c0c4f00d
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 23079893437
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0340f1f3c7ff1fcf3c31f0f033c3cf3f31
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc2ff0bfcdf00bf02f3343cdfc340cd3334fcd
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffffe30ffc3f03f8cfef0f8f3efcfbcfe
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 23079893457
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8c0df0c40f1f0f003000f0c3c30c7c0d
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 23079893537
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc00f0c3c00c00f00fc3c3c
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcc2ff08c3eff37c023c37f0df337f02
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff3f8ffefcf80fe33fbffe
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 23079893557
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc37c0d3c37cf1fcc40f13037f3c0cf0f3c30f00300cc003cf0f3c31
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcfe03f8cfe30fcf3e30fbc3efc08ccdf337c02f30bf3e
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 23463901217
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f02f008f02fc37c0d3c34c0200340f1f3c7c3100c0031fcc4c0d
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fc30300ffc3f33fbf3e03fbc3ef308c3e3cfbcfe
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 24103901217
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08c02f008f0d3037c0dfc343f103c7cf1f0c403003c0031fcc400d
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00ffcfe0cccc3f03f8f3efcf8c3e030bcc2f0f8cfe
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 23079909217
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03f8c3ef0f8cfef008c0df037c3100c0c3103c403e
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 23463917217
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2f30bc023c37f0dfc0bcf13037f3100c3c3103c7c0d
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fcc3ff0fccfef3fbf3ef0f8f3e03f8303
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 24103917217
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc080c2fc37c0d3c37c020fc40f1f3c7c3100c00f0fcc4c0d
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f0ccc03ff0fc0fe33f8f3e30fbc3efcfbcfe
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 23079933237
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cf1f3c4c3df033c3100c3030f0c00f1
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30ffc3ef3f7c0230f80fe
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 23079933257
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb78bd934542de2033d152288bd934542de20001150b7ccd93ab08a22000115228880cf4542df2f64eac0b7c80cfab08a32f64eac0b7c8000a980000000060228c8000a988a32033eac228ccd93ab0
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc50c9b333405bb26cccd016e67b333511419ecccdbc5067b3335114326cccdbc50001b2f400000032814450001b2f6f1400002812de3364d151114000028101560000a0405b8006cbd
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373184992340) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2de2033d88a288bd93622000a000163a28280003022aca0000c0a28880cf622bc50c9d639405b99f58e54450c9d639511419f58e5bc50005639405b80158e5bc5067d639405bb2758e5
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc50c9b271c05bb26c9c7016e67b271d11419ec9c7bc5067b271d114326c9c7bc500019e5c002cd93bde44500019e5c00280cfbae8a23364d888b78cd93622000af64ef780558006797
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788325283362) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173599901925) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1364dec980cf64d867b00030000), (unpackWindows 8 3 5 0x16e5bc628880abbc5088a00028000), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373184992340) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788325283362) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173599901925) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 23079933337
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c3c300033c0c
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef3f7c0230f8cfe
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 23079933357
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd30f7c3df0c4030f0c3c0c03c7cfd
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 23079933377
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f7c3100c3c30f0300f1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef008c3ef0f8cfe
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 23079933397
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd30f7c3df0c4030f0c3c0c03c7cfd
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 23079933437
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd30f7c3df0c4030f0c3c3c03c7cfd
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 23079933457
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd30f7c3df0c4030f0c3c3c03c7cfd
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 23079933477
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd30f7c3df0c4030f0c3c3c03c7cfd
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 23079933537
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe3ffbc0230fbcfdf0f4cfdfff40fe
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 23079933557
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd30f7c3df0c4030f0c3c3c03c7cfd
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 23079933577
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd30f7c3df0c4030f0c3c3c03c7cfd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 23079933597
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc3d33f7cfdf0c40f100c3c30f0f0c3d
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 23079941217
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f03f8cfef3fbc3df0080f100c3c3130f4c3e
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 23079949217
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f03f8cfef3fbc3df0080f100c3c3130f4c3e
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 23143957217
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f40f100c3030f0c4cf1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fccfe30fbc3e03fbcfe
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 23783957217
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fccfe30f80fef3fbcfdf0f4cfd03c4030f0c3c3130f7c02
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 23079973237
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cccf0c40f103330cc00c000cc030ccc
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fef0f7c0230fb0fe
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 23079973257
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330ff0ffc3cf000c00f033c03f0
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f10fc7fccf3303cc3f33c31
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff70fd30f7c3d03f7cfd
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffe30fccfef008c3e03fbcfe
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 23079973277
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f13333ccc00c00ccc330c31
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3f8c3f30f80fef00803ec0fb0fe
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 23079973337
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f40f1f3c7c313333cccfcc7f0c0c30f0c30300300cc000cf0300cc
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcfe03f8cfe30fcf3e30fbc3efc08f3dfcf7c02f30bf3e
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 23079973357
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f0c3f83cfefc008033d3ccf4303e00fc4f031003c430cc000c00cf00f330f03d
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 23079973377
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f7f03d0c3c4f0f1fc3c4f031fc0c4f0cc000c030ccfc33000f1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f0c3f8f0fefc3f8333e3ccfbf03e0c0f8f03e00cfbf33e
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 23079973437
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0fe33fbcfef3f7c0230f7c3d33f4c3e
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 23079973457
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbc0230f8cfe30f7c3103c4cfc00c00fcf3f3c3d
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 23079973477
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fe30fbc3e33fbc3d03c4c3df3f003003f0cfcf0c7c02
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 23079973497
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbc0230f8cfe30f7c3103c4cfc00c00fcf3f3c3d
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 23079973537
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f003f03fc
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3f8ffef008c3ef0f7cfdfff40fe
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 23079973557
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3dfff3c3103c7cfc0ff00fc00c03f033f0ffc
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe3ffbc0230f8ffdf3f43fdfff40fe
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 23079981217
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d00c3c3103c7c3d
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f8ffe30fc0fefff7c0230f8cfe
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 23079989217
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f03f8cfef3fbc3df0080f100c3c3130f4c3e
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 23463997217
noncomputable def c994tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d03c7cf100c3c31fcc7ff1
noncomputable def c994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3083c2ff0bc02f3f4ffdfff7f02
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c994tll c994tlr
noncomputable def c994trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c994trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tll.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tlr.values = true := by
  decide +kernel
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trl.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trr.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 24103997217
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43f1ffc4c3dfcc40f100c00f0f0c7cf1
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0bf02f3083c23ff7ffdfcf4cfdf3f7c02
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffe03f8cfef0f8f3efcfbcfe
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 24423845237
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f1f0083cc00c000c0333c31
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 24423845297
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0230f80030f33c3100c000c03300f1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 24423845497
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3c3f008c3ef0c403003f03fc03c4c3f
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
