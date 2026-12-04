import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c701M : Machine 4 := unpackMachine4 7723417397
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c030f03c3c03cf03f0c0f330000c0f030030c0ff30
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf010cf303fcc0300430cc3cfc03ff03ffc03ccc
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c80fcd0ff3430320f33403cd00c340f0d0c33433cd
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f000f80c3e00c3c03f20ccc80f320fcc80ff2
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 20523417397
noncomputable def c702tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff300ccc0f330fccc03c303f0c0f030000c03030fc0c3fc30
noncomputable def c702tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc03ff0ff3c033f03cfc00cf00f3c0f0f0003c030f0fc3c0fcf0
noncomputable def c702tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c702tlll c702tllr
noncomputable def c702tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3303ccc0fc33ff0c0c333fc0c0cc33f00cfffc0300c0f033f30c
noncomputable def c702tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034030d03c0400c100f040001030043fcc0cf33f3ccfff300301
noncomputable def c702tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c702tlrl c702tlrr
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c702tll c702tlr
noncomputable def c702trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf340fcd3f33403cd0cf34f0cd0333400cd03c343f0d0c3343ccd
noncomputable def c702trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc83f3200cc833323ccc80c320f0c830323ff3400323c0c8fc32
noncomputable def c702trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c702trll c702trlr
noncomputable def c702trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f83c3e3ffc8003e0c0f803f23cfc80cf2003c8f0f23f3c80ff2
noncomputable def c702trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfc3f00cfcf33f000fcf03f0fcf800fe033f80c3f
noncomputable def c702trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c702trrl c702trrr
noncomputable def c702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c702trl c702trr
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c702t⟩
theorem c702tlll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlll.values = true := by
  decide +kernel
theorem c702tllr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tllr.values = true := by
  decide +kernel
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c702tlll c702tllr (by decide +kernel) c702tlll_closed c702tllr_closed
theorem c702tlrl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlrl.values = true := by
  decide +kernel
theorem c702tlrr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlrr.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c702tlrl c702tlrr (by decide +kernel) c702tlrl_closed c702tlrr_closed
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702trll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trll.values = true := by
  decide +kernel
theorem c702trlr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trlr.values = true := by
  decide +kernel
theorem c702trl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c702trll c702trlr (by decide +kernel) c702trll_closed c702trlr_closed
theorem c702trrl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trrl.values = true := by
  decide +kernel
theorem c702trrr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trrr.values = true := by
  decide +kernel
theorem c702trr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c702trrl c702trrr (by decide +kernel) c702trrl_closed c702trrr_closed
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c702trl c702trr (by decide +kernel) c702trl_closed c702trr_closed
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1323417497
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c304030d3fc04fc0103c0400c1cc3f330f00c3f0f030000c3c0300c3c00c01
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03e3c03fc3f2f0cc803f2000f83032cc0c803cd0c33730cdf0f340332
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0xfcc3f00), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 20523417497
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f00fc8003e0c0c830cd00f340332003040c0103c0430f0000c0f0300c3f0030d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 21803417497
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f00fc8003e0c0c830cd00f340332003040c0103c0430f0000c0f0300c3f0030d
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 20523417597
noncomputable def c706tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeb6a000e76010a80039d8042b3b6933010adb5a4cc042bad6933000069397c0042a000d331ab38000180000000006008b38000180000034e5f0010a8eda4cc
noncomputable def c706tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ada8e769e8eb6b39da7a3adadb539d8eb6bad4e763ada80769e8eb6ba9ce763ada8ed39d8eb6a39ce763adace739d8eb6b69ce763adaced39d8
noncomputable def c706tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4044383271384) c706tlll c706tllr
noncomputable def c706tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x320100009cbc80410adb5a9e8eb6bad6a7a010aeb5a9e8eb6b3b6a7a010aceda9e8eb6ba9da7a3ada8eda9e8042a3b6a7a3adadb5a9e8
noncomputable def c706tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8beda76d3522fba9db4d40026b5ad2d22fa39db4d48bece76d35000801db4b57d68076d2d0001ad6a0440458003b1deb56000ec740025b5ad2d
noncomputable def c706tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15575057) c706tlrl c706tlrr
noncomputable def c706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4044477655528) c706tll c706tlr
noncomputable def c706trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5f5b6d4ed540085b53b555f5ba9ced557d68ed3b555f5b3b4ed557d68e73b555f5b39ced557d68073b55000039da1040006a76841002001ced557d6da73b55
noncomputable def c706trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8beceda6a622fb6d69a997d6800058e22fa000da988be8eda6a601160000e0bad580003820021ad4ed54045cedad7501176d6b5d4002000058e
noncomputable def c706trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638239910741) c706trll c706trlr
noncomputable def c706trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x80076aea5f5a39daba8045db49ee60117ad27b997d68076aea00216d4eb680086b53ada000834e56f800269395be002001ceb680458069ee6
noncomputable def c706trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x85b49cd70021ad2735d7d6eb5aaea0021ad6aba80080069cd75f5b3b6aba97d6db5aaea5f5b69daba97d6ea76aea5f5a3b6aba80085b5aaea
noncomputable def c706trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638209645290) c706trrl c706trrr
noncomputable def c706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601005336230) c706trl c706trr
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600908344629) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 3 5 0x6b5ab6b53b6876d69391a73a9dad3b4e761cec01db5a9db539da63b4f539da739ce639cc039eb49b69201a40018000), (unpackWindows 7 3 5 0x45f40082fadeb56022c0020000), c706t⟩
theorem c706tlll_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tlll.values = true := by
  decide +kernel
theorem c706tllr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tllr.values = true := by
  decide +kernel
theorem c706tll_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4044383271384) c706tlll c706tllr (by decide +kernel) c706tlll_closed c706tllr_closed
theorem c706tlrl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tlrl.values = true := by
  decide +kernel
theorem c706tlrr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tlrr.values = true := by
  decide +kernel
theorem c706tlr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15575057) c706tlrl c706tlrr (by decide +kernel) c706tlrl_closed c706tlrr_closed
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4044477655528) c706tll c706tlr (by decide +kernel) c706tll_closed c706tlr_closed
theorem c706trll_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trll.values = true := by
  decide +kernel
theorem c706trlr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trlr.values = true := by
  decide +kernel
theorem c706trl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638239910741) c706trll c706trlr (by decide +kernel) c706trll_closed c706trlr_closed
theorem c706trrl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trrl.values = true := by
  decide +kernel
theorem c706trrr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trrr.values = true := by
  decide +kernel
theorem c706trr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638209645290) c706trrl c706trrr (by decide +kernel) c706trrl_closed c706trrr_closed
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601005336230) c706trl c706trr (by decide +kernel) c706trl_closed c706trr_closed
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600908344629) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 107425297
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cf3efcf833ef3c803eccf8c323337ccd0304030f0c3c0cc304cf2
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 299425297
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340c100c3c30f0330c1
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ff3e000f33ef3c803e0cf8f3e
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 427425297
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c30f2000f8033e0030430cd000c0f0303c0303032
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 555425297
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033cfbf3e00f8cf2f3c833e30c8ccdf337c0c00c3c300307c32
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 875425297
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccf3efcf833ef3c803eccf8c323337ccd0304030f0c3c0cc304cf2
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 939425297
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccd30c80c100c3c30f0330c1
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccf3e00f833eccfbf3e
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 1131425297
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc133340c100c3c30f0330c1
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ccf8f3efcfb03e33cbcf200f833e
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 1195425297
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfb0330cfbcf200f8f3e30c8ccdf337c0c00c3c300304cf2
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 107425497
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334cc1f304ccdf0f00c100c3030f0c30c1
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ccf8f3efcfb03e33cbcf200f833e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 299425497
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccd30c80c100c3c30f0f30c1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00cf3e00f833eccfbf3e
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 427425497
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033cfbf3e00f8cf2f3c833ef3340c13334c3c00c3c30f0f0c32
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 491425497
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f034ccdf3340c100c3c30f0f0c0d
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cf8f3efcf8c3e33cbcf200fbc3e
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 555425497
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30c80c100c3c30f0f0ccd
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cf3efcfbc3ef3c803e30f833e
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 747425497
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbcf200f8f3e30c8ccdf337c3c00c3c300304cf2
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 875425497
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333cfbf3e00f8cf2f3c833e30c8ccdf337c3c00c3c300307c32
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 939425497
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbcf200f8f3e30c8ccdf337c3c00c3c300304cf2
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1131425497
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbcf200f8f3e30c8ccdf337c3c00c3c300304cf2
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1195425497
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f334c32f0c80c100c3c30f0f0ccd
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8f3e00fbc3e0cfbf3e
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1323433217
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc133343c1cf04fc1c3c00c100c3c3003c30c1
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f30f80fe30cbc3200fb0fe
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 2603433217
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30c803e0304030f0c0ccd
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 3883433237
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f00f8c3203cb03e33040c1c307c3000c30303030ccd
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 3883433337
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3203c803e30300c100c3c300030ccd
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 3883433377
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30c80f200f80c100c3c303030ccd
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 3883433437
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30c80f200f80c100c3c3030f0ccd
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 3883433477
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3c03e03cb0f20c3cc323337ccd0304030f0c0c3cc307c32
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 3883433537
noncomputable def c732tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbe32677d8044802675c8d80099d72d8c99df60497000243185c00090c0000000c00b1c0003004470000c0001099db48
noncomputable def c732tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x20c29ae9748d8a6ba5d0cc29ae974530a6ba5d14c27ae974be3ae97d823627ae9743309eba5d20c27ae974
noncomputable def c732tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 195668107104) c732tlll c732tllr
noncomputable def c732tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x42c00ce1d020ae96f0000000c4010009db3044032ba5bc0c1d267adf1876ba6b7cc1dae9adf0052ba5bc0
noncomputable def c732tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x14b697e48d82d9df92363be77e48d32da5f9234cb677e48d000a5b50c400296e051000a5b82054b677e48d
noncomputable def c732tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 151464758813) c732tlrl c732tlrr
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 105035459452) c732tll c732tlr
noncomputable def c732trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x3099ed6ebe3000449844800d73a8d80035ce8010000b0e8efa5f923442c0007028d10001c0ad8c001126
noncomputable def c732trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x20c297dd928d8a5f7648cc297dd92530a5f76494c277dd92020ae9b5ba36277dd923309df764a0c277dd92
noncomputable def c732trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1387949422) c732trll c732trlr
noncomputable def c732trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f8c99efae82da6b8e9a3be9ae3a6b63267beba3be7ae3a68ef0098e794b67ae3a682d9eb8e994b69ae3a6
noncomputable def c732trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f8df918bf0147e4c2dc081f930b7b637e462fef8c339847be3ae9beb801033922fb630ce611c031f930b7
noncomputable def c732trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 195668111278) c732trrl c732trrr
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 54559663006) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 140502361229) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 6 0xa6b9ebae9267a5f9df009003000), (unpackWindows 18 2 6 0x8305303308ef82d52d32dbe3b630208d80141128d100c10b004000), c732t⟩
theorem c732tlll_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tlll.values = true := by
  decide +kernel
theorem c732tllr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tllr.values = true := by
  decide +kernel
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 195668107104) c732tlll c732tllr (by decide +kernel) c732tlll_closed c732tllr_closed
theorem c732tlrl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tlrl.values = true := by
  decide +kernel
theorem c732tlrr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tlrr.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 151464758813) c732tlrl c732tlrr (by decide +kernel) c732tlrl_closed c732tlrr_closed
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 105035459452) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trll_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trll.values = true := by
  decide +kernel
theorem c732trlr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trlr.values = true := by
  decide +kernel
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1387949422) c732trll c732trlr (by decide +kernel) c732trll_closed c732trlr_closed
theorem c732trrl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trrl.values = true := by
  decide +kernel
theorem c732trrr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trrr.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 195668111278) c732trrl c732trrr (by decide +kernel) c732trrl_closed c732trrr_closed
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 54559663006) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 140502361229) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 3883433577
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80c100c3c3030f30c1
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c0fec3c803e30fb0fe
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 3883433597
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200f830f0304ccd00c3c3030f0c32
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 5291433217
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0c0c0c300f803230c800303340c10037c3000c0c300004ccd
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 5355433217
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c03e030cccd00c3c300304c32
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 5675433217
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd0f3c000c10c3343f30000c0f0300ccc030f0
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f03c0c00c30330c003e0c0c80c3200cc80303
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 5931433217
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32f337032c334c0d0334ccd33040c1c307c3000c0c303007cc1
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c00fc03f30f03ccf33fccc333c0f8033cccf0f3
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 5995433217
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f0f330f80f30c3fc32f334c32c304030f0c00c1333403e
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 6187433217
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3201000036dd44400536edbc8526adbb6f22a9ab6edbc8000801b6f2149a806dbc8000000006008938000180aa4e0000602a9a806dbc8
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x149a800048eaa6a000123804480003824d520000e08002000048e4d5236de1540a4ddb78554d52000dc740005db7529029236de155354ddb7855
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387842845) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x149ab6ed4deaa6adbb537949a806d4deaa6a01b537800536ed4de029376dead9354ddb7ab64d52000ead80a48db7ab64d5236dead8005006d4de
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa95db76c34d6576ddb0d35900036bb02a436ddb0d3590db76c3526adbc249ea9ab6f0927526a01ba49ea9a806e9270014dbc249c04900036bb
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537323815) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44157647542) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edb8db76dda01b40018000), (unpackWindows 8 3 5 0xaa6aa4d400526a9029202240020000), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387842845) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537323815) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44157647542) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 6251433217
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30c8fc1ff04ccdc3043c100c3c3003073c1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3f80f300f8c3e03fb0f3
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 7723433217
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000304f0f03f3c0f3f03f0c0f330000c0f030030c0ff30
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3f32000f80c3e0c0c83c320f33433cd0ff343332
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 9067433217
noncomputable def c743tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xac806f7c0001837bdf00006006f7c04a7201bdf02c9c806f7c04a72000df02c9c80037c00000000060089380001804a4e00006000ac80037c0
noncomputable def c743tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xacd1ef7c000190a3df0000651ef7c04a7347bdf02c9cd1ef7c04a72f7bdf02c9cbdef7c0b27237bdf000ac8def7c00018f7bdf000acbdef7c0
noncomputable def c743tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1278975342528) c743tllll c743tlllr
noncomputable def c743tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xac8e147c80018f851f200060e147c84a723851f22c9c8e147c84a732a3df02c9cca8f7c0b2730a3df000acc28f7c000192a3df000acca8f7c0
noncomputable def c743tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4a52000e074000000320100003851444044800381d4a734951f22c9cd2547c8b272f851f200acbe147c800194951f200acd2547c8
noncomputable def c743tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1279025825736) c743tllrl c743tllrr
noncomputable def c743tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1279030523840) c743tlll c743tllr
noncomputable def c743tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c94d25492505934952494164be14925002cf852495294d254925002c3852495294be149254a523852496c948e1492505923852496c94be14925
noncomputable def c743tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x164806f865001401be19400052545594a5201be196c94806f86500010a3ecc40004a8fb31000037becc40003defb31000147becc40003e14559
noncomputable def c743tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3039119653) c743tlrll c743tlrlr
noncomputable def c743tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x164d1ef865001547be1940053def8654a5347be196c94d1ef8654a52f7be196c94bdef865b25237be1941648def865001437be194164bdef865
noncomputable def c743tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x800012380054a8f86501120000e0929480003824a532a3e196c94ca8f865b2530a3e194164c28f86500150a3e194164ca8f865
noncomputable def c743tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276883040357) c743tlrrl c743tlrrr
noncomputable def c743tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276827859045) c743tlrl c743tlrr
noncomputable def c743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3063519655965) c743tll c743tlr
noncomputable def c743trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c948def4be059237bd2f8164806f4be002c01bd2f92948def4be0592000d2f9294806f4beb252000123929480034beb252000d2fac94806f4be
noncomputable def c743trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c94c28f4be05930a3d2f8164d1ef4be002d47bd2f9294c28f4be002cf7bd2f9294d1ef4be4a52f7bd2fac94bdef4be0592f7bd2fac94d1ef4be
noncomputable def c743trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2967401662) c743trlll c743trllr
noncomputable def c743trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c94be144be0592f8512f81648e144be002c38512f9294be144be002d2a3d2f92948e144be4a532a3d2fac94ca8f4be05932a3d2fac948e144be
noncomputable def c743trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb25237c33481648070cd2001401c33492948df0cd2002d49512f92948070cd24a5349512fac94d2544be059349512fac948070cd2
noncomputable def c743trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3017884862) c743trlrl c743trlrr
noncomputable def c743trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3022582974) c743trll c743trlr
noncomputable def c743trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1294c292cd2b2530a4b34ac94d1f0cd2059347c334800551f0cd20592f7c33480053df0cd2001437c3349294bdf0cd2b252f7c3349294d1f0cd2
noncomputable def c743trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12948df0a27b25237c289d2948070a27b25201c289c1648070a2705932a4b3480054a92cd200150a4b349294ca92cd2b2532a4b3480020070a27
noncomputable def c743trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95767047378) c743trrll c743trrlr
noncomputable def c743trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1294c292a27b2530a4a89ec94d1f0a27059347c289c00b51f0a270592f7c289c00b3df0a27002c37c289d294bdf0a27b252f7c289d294d1f0a27
noncomputable def c743trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12a4996c0003df062b000147c18ac000429265b05932a4a89c00b4a92a27002d0a4a89d294ca92a27b2532a4a89c0000df062b
noncomputable def c743trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95767046695) c743trrrl c743trrrr
noncomputable def c743trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95711857191) c743trrl c743trrr
noncomputable def c743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95711857874) c743trl c743trr
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276813247630) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x52547c2838525494292a3e0f7c06f80070951f0a3e8f7bdef1bde01bc0018000), (unpackWindows 8 3 5 0x2c0028164d9294a5202240020000), c743t⟩
theorem c743tllll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tllll.values = true := by
  decide +kernel
theorem c743tlllr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlllr.values = true := by
  decide +kernel
theorem c743tlll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1278975342528) c743tllll c743tlllr (by decide +kernel) c743tllll_closed c743tlllr_closed
theorem c743tllrl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tllrl.values = true := by
  decide +kernel
theorem c743tllrr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tllrr.values = true := by
  decide +kernel
theorem c743tllr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1279025825736) c743tllrl c743tllrr (by decide +kernel) c743tllrl_closed c743tllrr_closed
theorem c743tll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1279030523840) c743tlll c743tllr (by decide +kernel) c743tlll_closed c743tllr_closed
theorem c743tlrll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlrll.values = true := by
  decide +kernel
theorem c743tlrlr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlrlr.values = true := by
  decide +kernel
theorem c743tlrl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3039119653) c743tlrll c743tlrlr (by decide +kernel) c743tlrll_closed c743tlrlr_closed
theorem c743tlrrl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlrrl.values = true := by
  decide +kernel
theorem c743tlrrr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlrrr.values = true := by
  decide +kernel
theorem c743tlrr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276883040357) c743tlrrl c743tlrrr (by decide +kernel) c743tlrrl_closed c743tlrrr_closed
theorem c743tlr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276827859045) c743tlrl c743tlrr (by decide +kernel) c743tlrl_closed c743tlrr_closed
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3063519655965) c743tll c743tlr (by decide +kernel) c743tll_closed c743tlr_closed
theorem c743trlll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trlll.values = true := by
  decide +kernel
theorem c743trllr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trllr.values = true := by
  decide +kernel
theorem c743trll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2967401662) c743trlll c743trllr (by decide +kernel) c743trlll_closed c743trllr_closed
theorem c743trlrl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trlrl.values = true := by
  decide +kernel
theorem c743trlrr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trlrr.values = true := by
  decide +kernel
theorem c743trlr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3017884862) c743trlrl c743trlrr (by decide +kernel) c743trlrl_closed c743trlrr_closed
theorem c743trl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3022582974) c743trll c743trlr (by decide +kernel) c743trll_closed c743trlr_closed
theorem c743trrll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trrll.values = true := by
  decide +kernel
theorem c743trrlr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trrlr.values = true := by
  decide +kernel
theorem c743trrl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95767047378) c743trrll c743trrlr (by decide +kernel) c743trrll_closed c743trrlr_closed
theorem c743trrrl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trrrl.values = true := by
  decide +kernel
theorem c743trrrr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trrrr.values = true := by
  decide +kernel
theorem c743trrr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95767046695) c743trrrl c743trrrr (by decide +kernel) c743trrrl_closed c743trrrr_closed
theorem c743trr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95711857191) c743trrl c743trrr (by decide +kernel) c743trrl_closed c743trrr_closed
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95711857874) c743trl c743trr (by decide +kernel) c743trl_closed c743trr_closed
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276813247630) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 9131433217
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2094800391d0000000c8040000e565110112000e4740ac80037c80000000060089380001804a4e000060190c80037c8
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32001be5958c60e56851001401be5958c6006f8496320395a894006006f849031801be1240c60e56851
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53702126117) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x632001cb3698c800034be001401cb369904800048e01120000e0a0948000382000800012380c800034be
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x63192b5190c0064ad464303192b5190c0c60df2643641201cac9c0000df262b001837c990d8c60df2643
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537340711) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702954989925) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe5600e401bc0018000), (unpackWindows 11 3 5 0xc6400c8318c031800300053209825202240020000), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53702126117) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537340711) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702954989925) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 9387433217
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x304fff003004f3f03f3c033f00ffc0f0f03fcc030f03f0c000303c0c00c303ccc03cf0
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c0f0300c3c003e03cc83f32030f803320c0c83c3203f343ccd00f3433cd0ff343332
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 9451433217
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c003e03c0c033203f34303203cc830cd0300400c10cfc000303c0c030f00ffc003cd
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 9515433217
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c33433f00ffc00c010fcc030f0000c0f0300ccc03cf0
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c003e00c0c0f03030c8033200f340fcd0c0c80f32
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 9579433217
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f03c3c0f330000c0f0303f0c0ff30
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33400c10c334fff00cfc0f3f00ffc00c01
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c748tll c748tlr
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c0f0300c3c0003000f80c3e0300c0f3200cc833320c0c833cd03f343fcd0f0c83f32
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 9707433217
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f000f80f330c0c803cd03f340332003043ff00300430f0000c0f0300cfc030cd
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 9771433217
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2094800391d0000000c8040000e565110112000e4740ac80037c80000000060089380001804a4e0000601b0c80037c8
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x36001be595ad68e56851001401be595ad6806f8496b60395a894006806f849035a01be1240d68e56851
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57997093413) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b6001cb369ad800034be001401cb369b04800048e01120000e0a0948000382000800012380d800034be
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5b2b51b0c006cad46c3035b2b51b0c0d68df26c36c1201cac9c0000df26ab001a37c9b0dad68df26c3
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537340711) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844688910693) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe5600e401bc0018000), (unpackWindows 11 3 5 0xd6c00d835ad035a00340053609825202240020000), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57997093413) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537340711) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844688910693) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 9899433217
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03f3c033f03c3c0ff300c3c03cf03ccc0fc300ccc0f030000c030300f0c03f30
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3433cd0333400cd0c3343ccd0cc34300d0f0340c013ffc00001003043f0d
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc30f3030f83f32000f803330ccc83c3200cc830320ff340032030c80f32
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c0f0f3fc3cfccf00c3c0c0f3f03c000f0cfcc3ff33c03cf30f
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 10219433217
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf340c010030430cd0f3c033f0000c0f0300c3c03ff0
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f033cc03f303fcc003e0c0c8033203cc80f33
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 10539433217
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd0c3343330000c030303c0c000c1
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0cc30003c03030c0c80c32000f800c3
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 10667433217
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30430cd3cfc0f0f03f3c0fff00fcc033303ccc00c30000c0f0303f0c0ff30
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c0c3e0fcc8003e00c0c0c320f0c83fcd0f33433cd0c0c83332
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
