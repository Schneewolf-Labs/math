import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2191M : Machine 4 := unpackMachine4 18339277457
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4f3c00c3c300cf3f3c
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccc3f334c3ef0fbcc3
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 18403437217
noncomputable def c2192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc3f33030cc0f33033cc0cc303f0c0f030000c0c030fc0c3fc30
noncomputable def c2192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3430cd03034030d0cc3400f10c3c7fff0ff3c3f3f0000c43cf1
noncomputable def c2192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c2192tll c2192tlr
noncomputable def c2192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3e0000cfc3e3c0f83c3e3ccf830020f008f3cd0f334fccd3ff34303e
noncomputable def c2192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f3ff0c0c3f00cfc3cc33f30c30c30cc0c3f033c30cf3c3
noncomputable def c2192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c2192trl c2192trr
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2192t⟩
theorem c2192tll_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tll.values = true := by
  decide +kernel
theorem c2192tlr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tlr.values = true := by
  decide +kernel
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c2192tll c2192tlr (by decide +kernel) c2192tll_closed c2192tlr_closed
theorem c2192trl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192trl.values = true := by
  decide +kernel
theorem c2192trr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192trr.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c2192trl c2192trr (by decide +kernel) c2192trl_closed c2192trr_closed
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 18403597217
noncomputable def c2193tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x353d00009a9000a000f0d40005388281d4f4000143400059d6715d4cc0000a040000003281000000006000568000180314c0000a0400059c8281
noncomputable def c2193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa628000302998a0000c0805d59d674dd4f56759d3405d00749f1000001d391405d015674dd4f4055a6e405d59d69b9d4f5675a6e753d015674d
noncomputable def c2193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24965900729) c2193tll c2193tlr
noncomputable def c2193trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xba9baced5a9ea6eb3b56a7a9800ad5a2ea6ab3b56a7a9aaced5a000a3a73488ba98003d52000a0001a38002aaced22000aeb3b488ba9800ad5a
noncomputable def c2193trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xba9baceb6b9ea6eb3adacba9aaceb6b9ea6ab3adac002baceb6b2ea6002adae7a9800ab6b00003a7100c00000788970022000e98c002aaceb6b
noncomputable def c2193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61662211) c2193trl c2193trr
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725559403266) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe9cb3ac055803a3ace559c00280018000), (unpackWindows 10 3 5 0x353d00ba9ea65d4f53318a6998a53140028000), c2193t⟩
theorem c2193tll_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tll.values = true := by
  decide +kernel
theorem c2193tlr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tlr.values = true := by
  decide +kernel
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24965900729) c2193tll c2193tlr (by decide +kernel) c2193tll_closed c2193tlr_closed
theorem c2193trl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193trl.values = true := by
  decide +kernel
theorem c2193trr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193trr.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61662211) c2193trl c2193trr (by decide +kernel) c2193trl_closed c2193trr_closed
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725559403266) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 18403757217
noncomputable def c2194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ccb0003a25000001bb0b40028003a252d98000e8963660003a25659200006000000003281000000006000548000180b31200006000003b06281
noncomputable def c2194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23688e928d9000a000123a3188e928d9b4623a4a364b688e928d9000a3a4a3640588e928d92c6c3a4a2c631b0e928b1b46c3a4a2c4b188e928d9
noncomputable def c2194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24442906801) c2194tll c2194tlr
noncomputable def c2194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb1b00036528c6c000d94ad188074b4a2da201d2d2a3688074b4a016201d2d28b188074b4ab32c00012380028dd8b1a2d98000ecea3188074b4a
noncomputable def c2194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d9801d256ed1b00749330016000dd4cb66007495b016c01d24ccb1b0074933016c01b99880000dd8303000001d165e31b0074933
noncomputable def c2194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099624224338) c2194trl c2194trr
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2432562103438) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdd800e801b80018000), (unpackWindows 15 3 5 0x168da31b1636b32c02da36896d1b46318c4b1880b18d985b300028000), c2194t⟩
theorem c2194tll_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tll.values = true := by
  decide +kernel
theorem c2194tlr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tlr.values = true := by
  decide +kernel
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24442906801) c2194tll c2194tlr (by decide +kernel) c2194tll_closed c2194tlr_closed
theorem c2194trl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194trl.values = true := by
  decide +kernel
theorem c2194trr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194trr.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099624224338) c2194trl c2194trr (by decide +kernel) c2194trl_closed c2194trr_closed
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2432562103438) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 18405037217
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0cf3e30c8f3230f8003
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 18405197217
noncomputable def c2196tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x379d8000cc90001294b8f771d8000cc9000001cb8f771d800050d000a000ecd405d8252e3d0000000ca077938000281de760000a04e538000281000000006000568000180d94e0000a040004b88281
noncomputable def c2196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xceca0000e0a3bc800038229ca0000e0805d82528f10177294a3c72728000382000b294b95779dca52cc92ee2004b95779d8252cc9de76004b32771d8252cc9dc77294b32405d80728f1
noncomputable def c2196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3787490143433) c2196tll c2196tlr
noncomputable def c2196trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ee3294b72a3bcca52dca8ef2094b72b3bc8012dca2ee2094b72b3bc8252dca2ee2004b72b3bc8000dca2ee2000f728002ca5cda2000a0001a380028e5cda28ef2000372a3bc8012dca
noncomputable def c2196trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f294a5cc05aca52973001e094a5cc002ca5caef2ede004a5cc05a8252973001e000e56f71a800092b01760971f1c00000767970000397100c0004a5c40300012971e5cbb8800aaef
noncomputable def c2196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555371331018) c2196trl c2196trr
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555293397890) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94b83972529025200e400480018000), (unpackWindows 14 3 5 0x379dee3b01779de63bc9771de4fb29ce53e765c9ca53940028000), c2196t⟩
theorem c2196tll_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tll.values = true := by
  decide +kernel
theorem c2196tlr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tlr.values = true := by
  decide +kernel
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3787490143433) c2196tll c2196tlr (by decide +kernel) c2196tll_closed c2196tlr_closed
theorem c2196trl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trl.values = true := by
  decide +kernel
theorem c2196trr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trr.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555371331018) c2196trl c2196trr (by decide +kernel) c2196trl_closed c2196trr_closed
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555293397890) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 18405357217
noncomputable def c2197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5a8003925000001bacb40028003925ab6a000e495b5a8003925ad52000060000000032810000000060005480001806d5200006000003ac6281
noncomputable def c2197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae73ad16ada8dceb456d6a373ad16b5a8dceb45ad6a01bad14b568dceb452d5a01bad16ada806eb456d6a01bad1405a8dceb45
noncomputable def c2197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60615469) c2197tlll c2197tllr
noncomputable def c2197tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b9d6a9a2d5a000eae9b5a800048ead6a00012380028dd6a9aad6ae73ad14002800048e016ae73ad16adab9ceb456d6ae73ad16ada800048e
noncomputable def c2197tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a373aae8b568dceabaab6a373aae9b5a8dceabaab6a01baae9b5a806eaba6d6a000eaeab5a8003aba2d5a01baaeab5a806eaba
noncomputable def c2197tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871185082) c2197tlrl c2197tlrr
noncomputable def c2197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779194526533) c2197tll c2197tlr
noncomputable def c2197trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x39d6597016a375a2dc0000dd63030000e758c0c0000072597016a01b9b6805a8dce6daab6ae73aae9b5ab9ceabaad6ae73aae805ab9ce6da
noncomputable def c2197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab6a375a35db5a80728d7ad6a01ca35cb568dd68d7ad62000dd2cb5680728d70016000dd2ead8800374b6d62000dd2eada80728d7
noncomputable def c2197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24354056375) c2197trll c2197trlr
noncomputable def c2197trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b58806e75b00163739d6ead8806e75b2d6201b9d6db58806e75bab6ae75a35db5ab9d68d7ad6a375a35c002b9d68d72d5ae75a35eb5ab9d68d7
noncomputable def c2197trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad62e739d6ead8b9ce75b2d62e739d6db58b9ce75bad623739d6c005b9ce75bab623739d6cb588dce75b6d623739d6c058b9ce75b
noncomputable def c2197trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23771015003) c2197trrl c2197trrr
noncomputable def c2197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879733790935) c2197trl c2197trr
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779194526394) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe7586eb39ce1b9c01b80018000), (unpackWindows 7 3 5 0x15ad5b5ad5b5016a5ab40028000), c2197t⟩
theorem c2197tlll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlll.values = true := by
  decide +kernel
theorem c2197tllr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tllr.values = true := by
  decide +kernel
theorem c2197tll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60615469) c2197tlll c2197tllr (by decide +kernel) c2197tlll_closed c2197tllr_closed
theorem c2197tlrl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlrl.values = true := by
  decide +kernel
theorem c2197tlrr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlrr.values = true := by
  decide +kernel
theorem c2197tlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871185082) c2197tlrl c2197tlrr (by decide +kernel) c2197tlrl_closed c2197tlrr_closed
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779194526533) c2197tll c2197tlr (by decide +kernel) c2197tll_closed c2197tlr_closed
theorem c2197trll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trll.values = true := by
  decide +kernel
theorem c2197trlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trlr.values = true := by
  decide +kernel
theorem c2197trl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24354056375) c2197trll c2197trlr (by decide +kernel) c2197trll_closed c2197trlr_closed
theorem c2197trrl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trrl.values = true := by
  decide +kernel
theorem c2197trrr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trrr.values = true := by
  decide +kernel
theorem c2197trr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23771015003) c2197trrl c2197trrr (by decide +kernel) c2197trrl_closed c2197trrr_closed
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879733790935) c2197trl c2197trr (by decide +kernel) c2197trl_closed c2197trr_closed
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779194526394) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 18467437217
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff0ffc00f1fcc0cf000c3c300cc3cf0
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0ccc33f0c33e3f3400230f8f3e
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 18467597217
noncomputable def c2199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c2199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334cf0d00334c0cd30034cc0d00cc40f31003c4c30d
noncomputable def c2199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2199tll c2199tlr
noncomputable def c2199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f833c2000f8303e0300830c2333343ccd00f343cc2
noncomputable def c2199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f03c0c30c30f30c030300cf830030f00c3303
noncomputable def c2199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2199trl c2199trr
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2199t⟩
theorem c2199tll_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tll.values = true := by
  decide +kernel
theorem c2199tlr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tlr.values = true := by
  decide +kernel
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2199tll c2199tlr (by decide +kernel) c2199tll_closed c2199tlr_closed
theorem c2199trl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trl.values = true := by
  decide +kernel
theorem c2199trr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trr.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2199trl c2199trr (by decide +kernel) c2199trl_closed c2199trr_closed
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 18468237217
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0ccc33f0c33e3f3400230f8f3e
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 18469197217
noncomputable def c2201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff00fcc7f3f00ffc0fff0fc3c033f0000c0f0300c3c0f3f0
noncomputable def c2201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c83fcd3ff37ffcd3cf37f3cd0c337f0cd00f340fcd
noncomputable def c2201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2201tll c2201tlr
noncomputable def c2201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30cff3e03c0c30c33ccf80f3e3ffc8303e00cf83f3e
noncomputable def c2201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfcf33f03cfc3f3f3ff0fffc33cf0ff3c30ff0c033f
noncomputable def c2201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c2201trl c2201trr
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c2201t⟩
theorem c2201tll_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tll.values = true := by
  decide +kernel
theorem c2201tlr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tlr.values = true := by
  decide +kernel
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2201tll c2201tlr (by decide +kernel) c2201tll_closed c2201tlr_closed
theorem c2201trl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trl.values = true := by
  decide +kernel
theorem c2201trr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201trr.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c2201trl c2201trr (by decide +kernel) c2201trl_closed c2201trr_closed
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 18469997217
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0ccc33f0c33e3f3403230f8f3e
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 18470157217
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff003c4ccd33c3cf000c3c30fcc0ff0
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc303330cfc330f833e00c80f20fc8f3e
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 18723437217
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf1f034ccdf0c40f100c3030f0c0cf1
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf330fbc3ef0ccc3f
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 18723597217
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bc0d3337ccdf0c40f100c3c30c0c70f1
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff3ccc3f30fbc3333cfc3f
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 18723757217
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008ccdf33400203c70f100c3c30f0c7c0d
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff3ccc3f30fbc3333cfc3f
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 18723917217
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc0d3337ccdf0c40f100c3c3030c70f1
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff3ccc3fc0cfc3333cfc3f
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 18724397217
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf337c0203c4c0d00c3c30f0c7c0d
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff0cccf3f3ccc3f
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 18724557217
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccdf0080f100c3c30f0c7c0d
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 18724717217
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008ccdf3340f100c3c30f0c7c0d
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 18725037217
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 18725197217
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 18725357217
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 18725517217
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 18725997217
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 18726317217
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccdf0c80f100c3c30f0c7c0d
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33ffc3f33cfcf330fc33f
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 18787277217
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfcf30cffccd30f80f100c3c303337c3e
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 18979277257
noncomputable def c2218tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e7a0071c340000b4c70d00000071c34014eb4da8b28f3ad36a2c29e801c70d000026cb180014e01da8b28f3800018000000000600053800018000003b2c6028f38076a2c
noncomputable def c2218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc0003b453d30000ed14002d96991d000a000e474f47800391d3d1f65a64768f3a6cb4d00000000ca068f38ecb4d079e8b4c70d00538ecb4d0014e9b2d3400005963281
noncomputable def c2218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719991282740) c2218tll c2218tlr
noncomputable def c2218trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x726970000b4c9a5cf478ecb3a6000a3b2ce38002a6cb38e3d1e9b2ce99e7a59697d9000a0000e39e7a00037d93d3165a6d14a7a00037d929e965a5f64f47800038e
noncomputable def c2218trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa7a2d365e379e8b4d978de7a00765e3000001d978ca7a00765e30000b4d978cf4680038cb001b65a632de7a2d326bf79e801c9afca7a2d326bf001a000e32cf46d9698cb
noncomputable def c2218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719944361663) c2218trl c2218trr
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3314981701) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb4d803b26cb1d9765a40018000), (unpackWindows 7 3 5 0xf3d0a7a1e8fa3ce029c0028000), c2218t⟩
theorem c2218tll_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tll.values = true := by
  decide +kernel
theorem c2218tlr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tlr.values = true := by
  decide +kernel
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719991282740) c2218tll c2218tlr (by decide +kernel) c2218tll_closed c2218tlr_closed
theorem c2218trl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218trl.values = true := by
  decide +kernel
theorem c2218trr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218trr.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719944361663) c2218trl c2218trr (by decide +kernel) c2218trl_closed c2218trr_closed
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3314981701) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 18979277457
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3e33cc0f100c3c300ff0ccd
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 19043277217
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33ccff33cf8fcd30f83333337ff003c7f3000c3c30f3c03cd
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 19107277237
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff3fe30f83fe33cc0f1c3c700c00c3c303330ccd
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 19107277337
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3030c3333cf000c3c30fcc3ff0
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fccf3e3334fcd30f83fe
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 19107277397
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f83fe33cc0f100c3c303330ccd
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 19107277437
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334cfc00c3c30f0f3cfc
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf30ff8ffefffbcf3
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 19107277477
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ccdf337cfc00c3c3033f00f1
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf30ff8ffefffbcf3
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 19107277497
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8ccdf334c3e33f3cfc00c3c30f0f00f1
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff0cccf30ff8ffefffbcf3
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 19107277537
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ff8cf33fcccfe0fc4ccd30f83fe
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 19107277577
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f83fe33cc0f100c3c3033f0ccd
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 19107277597
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff8cfef334c3ef3fbcfc03c7c3c00c3c3033f0ccd
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc33f3cffcf3f0cccf3f0fff3f
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 20515277237
noncomputable def c2230tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5a5639360920b4800030c000a3936090a958e4d8244ad200006000000e4d180000000006016930000180015200006012b4800030c
noncomputable def c2230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812a68000df20b0a00037c85c28000df212b80072a345c1639360900548072a34016001ca8d20b80072a34
noncomputable def c2230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757405636644) c2230tll c2230tlr
noncomputable def c2230trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b8006f5d1015201bd744058006f5d14ae001bd744a9580039254ad2000d6660b48003599000a000e4956958003925
noncomputable def c2230trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b480726af000001c9a5c05480726af4ad201c9abcb0580034be5a5600012380028e4d48e2a56000d2f970580034be
noncomputable def c2230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c2230trl c2230trr
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77214337) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439340018000), (unpackWindows 12 3 5 0x82e095c00582e0b2c16b4aca95c1694ad202a40028000), c2230t⟩
theorem c2230tll_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tll.values = true := by
  decide +kernel
theorem c2230tlr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tlr.values = true := by
  decide +kernel
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757405636644) c2230tll c2230tlr (by decide +kernel) c2230tll_closed c2230tlr_closed
theorem c2230trl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trl.values = true := by
  decide +kernel
theorem c2230trr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trr.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c2230trl c2230trr (by decide +kernel) c2230trl_closed c2230trr_closed
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77214337) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 20515277257
noncomputable def c2231tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14eb4ba0b0053806e82c834e01ba0b00000dcb180000000006000538000180834e000060000025cb180
noncomputable def c2231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c1a000dc740003963281000a000dc760d3a5cb4c0014e372d3020d38dcb4c0014e972d3000000003281
noncomputable def c2231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2255844730924) c2231tll c2231tlr
noncomputable def c2231trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa372ce38002800038e3c1a0000e38a7839696b93c1ae5a5c74a7800036b969e0000dae5a7839696b9
noncomputable def c2231trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x69e0b4b96dda78006e5b729e0b4b96dc0002d2e5973c1a372ce98f06a5cb3a6000001b965ca78006e5b7
noncomputable def c2231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710718350) c2231trl c2231trr
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731289373) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb4b803725cb1b96e5a40018000), (unpackWindows 7 3 5 0xd3c0a781e0d834e029c0028000), c2231t⟩
theorem c2231tll_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tll.values = true := by
  decide +kernel
theorem c2231tlr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tlr.values = true := by
  decide +kernel
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2255844730924) c2231tll c2231tlr (by decide +kernel) c2231tll_closed c2231tlr_closed
theorem c2231trl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231trl.values = true := by
  decide +kernel
theorem c2231trr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231trr.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710718350) c2231trl c2231trr (by decide +kernel) c2231trl_closed c2231trr_closed
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731289373) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 20515437277
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1478ca06d040003999015601d2cf2d358074b3c0000000ca040000e8f1805da00001030055800018000000000602083000018044d600006017680e8f6a0
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d1e5ed0400747cf5da63a3d6d8abb00038529aec000e148002800058e8226000163a6bb51ed9c18226000e8b4abb51ed9c1b4100000c080028e8f58e
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103533) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a3c0018000), (unpackWindows 10 3 5 0x26bb15765da7044d7685a6b015768200028000), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103533) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 20516237277
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4f30c003c40cf0000c0f0303ccc0f00c
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc30fe0f3fbccc20f337c002f0308303e
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 20516557277
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33400f100fc430cd033c0f00c000c0f0303ccc0f30c
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f0f830fe0f3fbccc23c008f302f0308303e
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 20517197277
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d1e0000c3400280039250153134574000000032810001268ca040548072a34015315ca8d00000e4d1800000000060005480001800000b93460005480d15d0
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9a00068bf2a68689a2fca9a1a2b7ca000001c9a5c0004572697000a3935238002ae4d48e4d1e0344cb5347c4d132d000a0001238a9a00037ca
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698530085) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x115c803944d101a2b9347269a2b344c00180018000), (unpackWindows 4 3 5 0x2a6802a40028000), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698530085) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 20517357277
noncomputable def c2236tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x934e01c24f0053807092c014ef4c24b00000e0b180000000006000538000180934e0000600000260b180
noncomputable def c2236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c9a000e0740004163281000a000e0764d3a60f4c8014e383d3224d38e0f4c8014e983d3200000003281
noncomputable def c2236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2530739423548) c2236tll c2236tlr
noncomputable def c2236trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x29e4000db08f268e0f3a63c9a983ce980028e0b38e3c9b07a6074002800038e3c9a0000e38002a60b38e
noncomputable def c2236trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x69e4f4c1edda7900707b729e4f4c1edc0003d3059729e507a5b09a7941e96c2000001c165ca7900707b7
noncomputable def c2236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1819187099330) c2236trl c2236trr
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740202525) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3d3000e0983c707a60b1c1707a40018000), (unpackWindows 7 3 5 0xd3c8a791e4d934e029c0028000), c2236t⟩
theorem c2236tll_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tll.values = true := by
  decide +kernel
theorem c2236tlr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tlr.values = true := by
  decide +kernel
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2530739423548) c2236tll c2236tlr (by decide +kernel) c2236tll_closed c2236tlr_closed
theorem c2236trl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236trl.values = true := by
  decide +kernel
theorem c2236trr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236trr.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1819187099330) c2236trl c2236trr (by decide +kernel) c2236trl_closed c2236trr_closed
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740202525) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 20517837277
noncomputable def c2237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc430cd3cc30ff0c003c4f3f03ffc0f0f0000c0f030033c0f00c
noncomputable def c2237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc303e0c3f83cfef33cbc3f20ff37c032f03cbcff2
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2237t⟩
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 2) c2237tl.values = true := by
  decide +kernel
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 2) c2237tr.values = true := by
  decide +kernel
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 2) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 21283277297
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d1e0000c3400280038250153334d74000000032810001068ca040548070a34015335c28d00000e0d1800000000060005480001800000b83460005480d35d0
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9a00037c32a6869adf0c0004d706972a68001a6fca9a1a669bf000a3835238002ae0d48e4d1e034ccb5347ccd332d000a00012380000070697
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698791973) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1334c069cd7000e0b8347069a6b34cc00180018000), (unpackWindows 4 3 5 0x2a6802a40028000), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698791973) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 21347277297
noncomputable def c2239tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x934e01ba510053806e92c014f14ba4b00000dcb180000000006000538000180934e000060000025cb180
noncomputable def c2239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c9a000dc740003963281000a000dc764d3a5d14c8014e37453224d38dd14c8014e97453200000003281
noncomputable def c2239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2530747803972) c2239tll c2239tlr
noncomputable def c2239trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b965cf268dd13a63c9a9744e980028dcb38e3c9ae8a5c74002800038e3c9a0000e38002a5cb38e
noncomputable def c2239trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x69e4e8a5aeda7900036bb29e4e8a5aeda79452e8b729e401ba2dda79006e8b729e514ba2dca7900036bb
noncomputable def c2239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72541591) c2239trl c2239trr
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732075805) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x25d11ba314b803725cb1b96e8a40018000), (unpackWindows 7 3 5 0xd3c8a791e4d934e029c0028000), c2239t⟩
theorem c2239tll_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tll.values = true := by
  decide +kernel
theorem c2239tlr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tlr.values = true := by
  decide +kernel
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2530747803972) c2239tll c2239tlr (by decide +kernel) c2239tll_closed c2239tlr_closed
theorem c2239trl_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239trl.values = true := by
  decide +kernel
theorem c2239trr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239trr.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72541591) c2239trl c2239trr (by decide +kernel) c2239trl_closed c2239trr_closed
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732075805) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 20515277337
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0c03c3cf000c3c30fcc3ff0
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf3e33f8ffe3334fcdff300f10fc4c3e
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 20515277357
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccfe3ff803f3f34c3e3034f0d3334f3e
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 20515277377
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc3c0cfc300f000c3c30fcc3cf0
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff8fcd03c43f13334c3e
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 20643277397
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0cfc300cc03c3cf000c3c30fcc3ff0
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcffe0c0cc3f30f8f3e0fc4ccd3f34cfe
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 21283277397
noncomputable def c2244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33ff0f0300f000c3c30fcc3cf0
noncomputable def c2244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f13fc40f13333cccff30cf1
noncomputable def c2244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2244tll c2244tlr
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffff8333f0ffcfefcf8cfef0f8fcdff34c3e3cf8ffe
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244tll_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tll.values = true := by
  decide +kernel
theorem c2244tlr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tlr.values = true := by
  decide +kernel
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2244tll c2244tlr (by decide +kernel) c2244tll_closed c2244tlr_closed
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 20515277437
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcffe3cf8cfe0cfcfcdff34ccd03c43f1f334c3e
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 20515437457
noncomputable def c2246tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3fc30f0cc0f330fc0c3cc30000c3c0303c0c0fc30
noncomputable def c2246tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0fc3c00cf0f33c3c0f03fcc3ff30003c0f0f0
noncomputable def c2246tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249648) c2246tllll c2246tlllr
noncomputable def c2246tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0f3f03cf30f0fc3cfffc3c03cf0fc3f3f0f3fc0f03c
noncomputable def c2246tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fc003f3c0fc0c3f0ff3c3ccf3f33cf3cf3ff3c
noncomputable def c2246tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c2246tllrl c2246tllrr
noncomputable def c2246tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c2246tlll c2246tllr
noncomputable def c2246tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff3fcfcf0ff3f3fc0f3f33cfcfc3f00cfcf33f0fcfc
noncomputable def c2246tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fccc73f31ffcc7fc31cc0c7f031cf0c73331
noncomputable def c2246tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2246tlrll c2246tlrlr
noncomputable def c2246tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc733f13cfc7f3f13f3c7fcf13c3c7f0f1cf3c403f1
noncomputable def c2246tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0d0f0373c0d3f034f00dfffc4300dcc037f00d
noncomputable def c2246tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2246tlrrl c2246tlrrr
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c2246tlrl c2246tlrr
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2246tll c2246tlr
noncomputable def c2246trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c337ff0d0c33730cd0fc373f0dccc34f30dfcc34ff0d
noncomputable def c2246trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcdccf34f3cdfcf37fccd0f3373ccd3f33433cd
noncomputable def c2246trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2246trlll c2246trllr
noncomputable def c2246trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30bf3023fc0bff023f00bfc02fff34f002fc008f302
noncomputable def c2246trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03efff08303e3c0fbf3c23f30bfcc23cf08ffc2
noncomputable def c2246trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c2246trlrl c2246trlrr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2246trll c2246trlr
noncomputable def c2246trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f830fe3c3fbf0fefccf8ff3e3f0fbfc3e3ccfbff3e
noncomputable def c2246trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f000ffc03f0c0fcfffeff3f8f3fefcffbfffe
noncomputable def c2246trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c2246trrll c2246trrlr
noncomputable def c2246trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f3f0fffc3f00cfc3c3ffc0fc0c3ff30ff3c3f
noncomputable def c2246trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f0fcff3f3f3fcfc0f3fcccfcf33ffccffcf3f
noncomputable def c2246trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c2246trrrl c2246trrrr
noncomputable def c2246trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c2246trrl c2246trrr
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3f00), c2246t⟩
theorem c2246tllll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tllll.values = true := by
  decide +kernel
theorem c2246tlllr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlllr.values = true := by
  decide +kernel
theorem c2246tlll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249648) c2246tllll c2246tlllr (by decide +kernel) c2246tllll_closed c2246tlllr_closed
theorem c2246tllrl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tllrl.values = true := by
  decide +kernel
theorem c2246tllrr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tllrr.values = true := by
  decide +kernel
theorem c2246tllr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c2246tllrl c2246tllrr (by decide +kernel) c2246tllrl_closed c2246tllrr_closed
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c2246tlll c2246tllr (by decide +kernel) c2246tlll_closed c2246tllr_closed
theorem c2246tlrll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlrll.values = true := by
  decide +kernel
theorem c2246tlrlr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlrlr.values = true := by
  decide +kernel
theorem c2246tlrl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2246tlrll c2246tlrlr (by decide +kernel) c2246tlrll_closed c2246tlrlr_closed
theorem c2246tlrrl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlrrl.values = true := by
  decide +kernel
theorem c2246tlrrr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlrrr.values = true := by
  decide +kernel
theorem c2246tlrr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2246tlrrl c2246tlrrr (by decide +kernel) c2246tlrrl_closed c2246tlrrr_closed
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c2246tlrl c2246tlrr (by decide +kernel) c2246tlrl_closed c2246tlrr_closed
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trlll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trlll.values = true := by
  decide +kernel
theorem c2246trllr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trllr.values = true := by
  decide +kernel
theorem c2246trll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2246trlll c2246trllr (by decide +kernel) c2246trlll_closed c2246trllr_closed
theorem c2246trlrl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trlrl.values = true := by
  decide +kernel
theorem c2246trlrr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trlrr.values = true := by
  decide +kernel
theorem c2246trlr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c2246trlrl c2246trlrr (by decide +kernel) c2246trlrl_closed c2246trlrr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2246trll c2246trlr (by decide +kernel) c2246trll_closed c2246trlr_closed
theorem c2246trrll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trrll.values = true := by
  decide +kernel
theorem c2246trrlr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trrlr.values = true := by
  decide +kernel
theorem c2246trrl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c2246trrll c2246trrlr (by decide +kernel) c2246trrll_closed c2246trrlr_closed
theorem c2246trrrl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trrrl.values = true := by
  decide +kernel
theorem c2246trrrr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trrrr.values = true := by
  decide +kernel
theorem c2246trrr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c2246trrrl c2246trrrr (by decide +kernel) c2246trrrl_closed c2246trrrr_closed
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c2246trrl c2246trrr (by decide +kernel) c2246trrl_closed c2246trrr_closed
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 20516237457
noncomputable def c2247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c343f1ffc4c0dfcc40f1f3f3ffcf0c7cf1
noncomputable def c2247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2247tll c2247tlr
noncomputable def c2247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cfbcc2ff08c3eff37c023337ccd3f37f02
noncomputable def c2247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2247trl c2247trr
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2247t⟩
theorem c2247tll_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tll.values = true := by
  decide +kernel
theorem c2247tlr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tlr.values = true := by
  decide +kernel
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2247tll c2247tlr (by decide +kernel) c2247tll_closed c2247tlr_closed
theorem c2247trl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247trl.values = true := by
  decide +kernel
theorem c2247trr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247trr.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2247trl c2247trr (by decide +kernel) c2247trl_closed c2247trr_closed
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 20516397457
noncomputable def c2248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c2248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2248tll c2248tlr
noncomputable def c2248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbfc230fbc3ef00bf02f334fcdff37cc2
noncomputable def c2248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2248trl c2248trr
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248tll_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tll.values = true := by
  decide +kernel
theorem c2248tlr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tlr.values = true := by
  decide +kernel
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2248tll c2248tlr (by decide +kernel) c2248tll_closed c2248tlr_closed
theorem c2248trl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248trl.values = true := by
  decide +kernel
theorem c2248trr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248trr.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2248trl c2248trr (by decide +kernel) c2248trl_closed c2248trr_closed
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 20516557457
noncomputable def c2249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c2249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2249tll c2249tlr
noncomputable def c2249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbfc230fbc3ef00bf02f334fcdff37cc2
noncomputable def c2249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2249trl c2249trr
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249tll_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tll.values = true := by
  decide +kernel
theorem c2249tlr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tlr.values = true := by
  decide +kernel
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2249tll c2249tlr (by decide +kernel) c2249tll_closed c2249tlr_closed
theorem c2249trl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249trl.values = true := by
  decide +kernel
theorem c2249trr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249trr.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2249trl c2249trr (by decide +kernel) c2249trl_closed c2249trr_closed
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 20516717457
noncomputable def c2250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c2250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2250tll c2250tlr
noncomputable def c2250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbfc230fbc3ef00bf02f334fcdff37cc2
noncomputable def c2250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2250trl c2250trr
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250tll_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tll.values = true := by
  decide +kernel
theorem c2250tlr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tlr.values = true := by
  decide +kernel
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2250tll c2250tlr (by decide +kernel) c2250tll_closed c2250tlr_closed
theorem c2250trl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250trl.values = true := by
  decide +kernel
theorem c2250trr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250trr.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2250trl c2250trr (by decide +kernel) c2250trl_closed c2250trr_closed
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 20517037457
noncomputable def c2251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c2251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2251tll c2251tlr
noncomputable def c2251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2251trl c2251trr
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2251t⟩
theorem c2251tll_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tll.values = true := by
  decide +kernel
theorem c2251tlr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tlr.values = true := by
  decide +kernel
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2251tll c2251tlr (by decide +kernel) c2251tll_closed c2251tlr_closed
theorem c2251trl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251trl.values = true := by
  decide +kernel
theorem c2251trr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251trr.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2251trl c2251trr (by decide +kernel) c2251trl_closed c2251trr_closed
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 20517197457
noncomputable def c2252tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2252tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c2252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2252tll c2252tlr
noncomputable def c2252trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2252trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2252trl c2252trr
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252tll_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tll.values = true := by
  decide +kernel
theorem c2252tlr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tlr.values = true := by
  decide +kernel
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2252tll c2252tlr (by decide +kernel) c2252tll_closed c2252tlr_closed
theorem c2252trl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252trl.values = true := by
  decide +kernel
theorem c2252trr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252trr.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2252trl c2252trr (by decide +kernel) c2252trl_closed c2252trr_closed
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 20517357457
noncomputable def c2253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c2253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2253tll c2253tlr
noncomputable def c2253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2253trl c2253trr
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2253t⟩
theorem c2253tll_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tll.values = true := by
  decide +kernel
theorem c2253tlr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tlr.values = true := by
  decide +kernel
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2253tll c2253tlr (by decide +kernel) c2253tll_closed c2253tlr_closed
theorem c2253trl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253trl.values = true := by
  decide +kernel
theorem c2253trr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253trr.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2253trl c2253trr (by decide +kernel) c2253trl_closed c2253trr_closed
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 20517837457
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37ff13037c0d03c7cf1fff3c31fcc43f1
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cfbcf2ffc8c3eff37c323337ccd3f37f32
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
