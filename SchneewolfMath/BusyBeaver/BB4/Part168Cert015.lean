import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1022M : Machine 4 := unpackMachine4 24071853217
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00830c23003403f130fc4c30d003c70cf0300c700f0000c30030033c0c0f1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc03330f33b3cce300ff300e0c33b3cc2033083cc20c03b30ce
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 24071869217
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0080002c0008c30d30034030d00f3403f1300c400f1033c00030003c030f00f3c0000d
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f30cccc03f300cc3cce000cc03330c338300e003380cc2c030830c2c33080cce
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 24071893217
noncomputable def c1024tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c43330cccc00cf00f0c33c30000c03030cc0c00330
noncomputable def c1024tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334cc0d30c3400cd333c403f1003c4c0f1033c4c00d
noncomputable def c1024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1024tll c1024tlr
noncomputable def c1024trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc0380cc20f30b3cc2ccc0830c2333373002cf00b30c2
noncomputable def c1024trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfcc03f330fc033f0c3383ccecf038330eccc380333
noncomputable def c1024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1024trl c1024trr
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1024t⟩
theorem c1024tll_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tll.values = true := by
  decide +kernel
theorem c1024tlr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tlr.values = true := by
  decide +kernel
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1024tll c1024tlr (by decide +kernel) c1024tll_closed c1024tlr_closed
theorem c1024trl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024trl.values = true := by
  decide +kernel
theorem c1024trr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024trr.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1024trl c1024trr (by decide +kernel) c1024trl_closed c1024trr_closed
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 24071901217
noncomputable def c1025tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc43c3130cc400f1300c43031000c00cf0000c4cc31
noncomputable def c1025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f008f0020f00b3c0230c343002300340c0d330373002
noncomputable def c1025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1025tll c1025tlr
noncomputable def c1025trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33b3cc20c0383c0ecc3080cc23cc0800c20c3083cc2
noncomputable def c1025trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f330fc3c3f00cfcc03f0f3380333000fc303f
noncomputable def c1025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1025trl c1025trr
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1025t⟩
theorem c1025tll_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tll.values = true := by
  decide +kernel
theorem c1025tlr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tlr.values = true := by
  decide +kernel
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1025tll c1025tlr (by decide +kernel) c1025tll_closed c1025tlr_closed
theorem c1025trl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trl.values = true := by
  decide +kernel
theorem c1025trr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trr.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1025trl c1025trr (by decide +kernel) c1025trl_closed c1025trr_closed
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 24071909217
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333020f00b3c020c008cc0d30c37300200fc4c331003c4c031000c00cf0330c4c00d
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f330fc033f000fc3cce00cccc03f0f03b3cc20c0380cc20c30b30c20f30830ce
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 24071941217
noncomputable def c1027tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53ae03363254e749b2bb5739d26caed5ce719b2bb52a9c66caed54e719b2bb52a9d26caed4aaab64d899bc70000226711c00008990000000ca0400000001800000d32460005500002810000648ca0405549a6aa5
noncomputable def c1027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8e22001b0d800280cd92a75e2001b0d8002800050e8e220000c08000364d302000ad32543b11c364d8c9ac70d936326f1c364d8c953aed936326b1c00cd8c9bc70033632711c00cd8c973aed936324aa28000302
noncomputable def c1027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987362740425) c1027tll c1027tlr
noncomputable def c1027trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1269920dd78b64d9628e22d93658a38880cd96255620336589d7880cd9625562d9365894e7364d75e0154d935d58aa7364d75e75e326cb0d9d7899b2c368e2266cb0d9558c9b2c368e2326cb0d9ce7364d75e
noncomputable def c1027trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc47126c9b1eb1c49b26c7bc7126c9b1d4ebc9b26c7c47066c9b1caaac9b26c773af26c9b1eb1c19b26c753ae66c9b1dceb99b26c7c4700019b1c00019b2697ac700019b1ef1c00066c72aaa66c9b1ef1c19b26c7
noncomputable def c1027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817040023) c1027trl c1027trr
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466892495926) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x936466c9b2680cd699326980030000), (unpackWindows 15 3 5 0x188e2f1c563873aea75caaac71175e2aac5ce729ce2a9c02a80028000), c1027t⟩
theorem c1027tll_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tll.values = true := by
  decide +kernel
theorem c1027tlr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tlr.values = true := by
  decide +kernel
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987362740425) c1027tll c1027tlr (by decide +kernel) c1027tll_closed c1027tlr_closed
theorem c1027trl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trl.values = true := by
  decide +kernel
theorem c1027trr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trr.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817040023) c1027trl c1027trr (by decide +kernel) c1027trl_closed c1027trr_closed
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466892495926) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 24071949217
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc308c33dcc00830c2003c403f1000c00cf0300c4c03d
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f00cccc03f00cfc30ce0f30b3cc20c0383cce
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 24071973217
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccfd30cf4c0fd03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fc033f0ff383cce0cf3803330c03830c203308cffd30ff40ffdcc00830ce
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 24071981217
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c7c0f10c3c730f1f00c400f1000c00cf0300c4c0f1
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c23c308c33dcc00830c2300f4033d0f3c73cf100fc7033d
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c1030tll c1030tlr
noncomputable def c1030trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce03338330eccc38f30e0c03b300e0f30b3cc23f308f00e
noncomputable def c1030trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccfcc33ff0cfc333f300ffc03ff33383cce00ccc033f
noncomputable def c1030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1030trl c1030trr
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030trl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trl.values = true := by
  decide +kernel
theorem c1030trr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trr.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1030trl c1030trr (by decide +kernel) c1030trl_closed c1030trr_closed
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 24071989217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc008c03d30cf400f1000c00cf0300c403f1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0333300fc30ce033083cc20c0383cce
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 24135845217
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330b30020c30b30c2303c40cf1000c0c031003c4ccf1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f00cccc03f00cfc330ecf308300ecc03b330e
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 24199845217
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc300e00cccc03fcc00830c2000c0c031003c40cc2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 24263845217
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f00cfc03f300ccc0cf303fcc30c20330800f1000c0c031cc008300e
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 24391845237
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0c330380c3330c0f1c3c700c00c000cc0c4c02
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 24391845257
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30cc0e030ccc3c3c703103c700c00c000c00c4c02
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 24391845277
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c3000f003c30cc02c3c4002c0c4030003300c03c4c0e
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 24391845297
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30c003030ccc330080f1c3c700c00c000cc0c4c0e
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 24391845377
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03f0030c300e0000c30c30c00800f100008c00c000c0000c300c73002
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 24391845397
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02303b0f133c7cf1c03303100c303000300f1
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc3f30c03ff00c0c3000f003300f0c3
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 24391845477
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0c330380c3330c0f1c3c703c00c003cc0c4c02
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 24391845497
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3303bc0e300f0c3
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 24391845557
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc300ff0c3303bc0e030ccc3
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 24455853217
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0c330380c3330c00dc0340f100c3031c3c4c02
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 24455893217
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c00d003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c3300fc330eccc3830c3cc008300e303340ccd33337300e
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 24455973217
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f400f103fc4c03d03fc03ff0000c030f00cfc0c031
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0cf383fce0c30f300230ff40ffd33ff4300e
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 24519845217
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30cc0e030ccc3003b0f1300b03100c003103c700e
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 24711845257
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc300e0c30c00f1000c0030c300c73002
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 24711845277
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333020030800f1cc00b3c02300c4cc31000c00c3000c30c331
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc3cc3300fccc3f0f03803030330b3cc20c03830c3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 24711845297
noncomputable def c1050tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x273419f465c9cd067e16c005419f465c2cd067d197005419f85b00000000060000019f4614000067e16c0b3419f85b0
noncomputable def c1050tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150033ef84b39bf0b9a19ce6fc2e684002bf0b9a10000000ca040003f0b28145f40002264059bf0b9a1
noncomputable def c1050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548578945) c1050tll c1050tlr
noncomputable def c1050trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8b8006d3e016667e10b8b3999f842e9ce667e10b8002800040e9cd0033ef84a828000302bea20000c0800299f842e
noncomputable def c1050trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a2e033e9ae68600cfc532a2e033e9ac00600cfc5301500019e5c00280cfa2345f40019f1ca8600cfc53
noncomputable def c1050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648786890046) c1050trl c1050trr
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769873738721) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33f0033c0030000), (unpackWindows 11 3 5 0x8bea68b95179ce659cc059ce682cd002a00028000), c1050t⟩
theorem c1050tll_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tll.values = true := by
  decide +kernel
theorem c1050tlr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tlr.values = true := by
  decide +kernel
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548578945) c1050tll c1050tlr (by decide +kernel) c1050tll_closed c1050tlr_closed
theorem c1050trl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050trl.values = true := by
  decide +kernel
theorem c1050trr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050trr.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648786890046) c1050trl c1050trr (by decide +kernel) c1050trl_closed c1050trr_closed
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769873738721) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 24711845337
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0230cc400f1cc008c031000c00c3000c30cc31
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f30cc03f330fc3c0ecc30b3cc20c03830c3
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 24711845377
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0b30020300b3c02330c4c331000c0030c300c400f1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f30cc03f330fc0003cf308300e0f03830c3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 24711845397
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33302003c73002cf008cc31000c0030c300c4c331
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f30cc03f330fc0c03cf308300e0f03830c3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 24711845457
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7c031003c430f13ccf3f33c000c0033c0ccf0c031
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f3c30ff0c3300fff00ecc008300e3c03830c3
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 24711845477
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c20f30b3002033c4ccf10c308c031003c4033c000c0033030cf0c0f1
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f0f30f3cc3300fc30c3cc30c330e0c03b300eccc380cc3
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 24711845497
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc300e0c30c00f1000c0033c300c73002
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 24711845557
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3500cfbd19ce6fa366a405500cfbd10166fa366a557c0000899000afa366a4b39be8d9a90000000ca0673519f46dc01500000a0405519f46dc0000000060000019f46942cd467d1b700003e8d281
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aae033e98e6ab80cfa63000a033e88e6ab8006c3e01500019e5d57c00067c79ce667d14d805999f45362ce667d14d8002800040e2a0a0000c0af888000302000a67d14d8aab8006c3e
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694287522769) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33e8033c0030000), (unpackWindows 12 3 5 0x55f1355caabce732ce602ce735166a015402a00028000), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694287522769) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 24711845577
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0800f1cc00b3c02300c4cc31000c00c3000cf0c331
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc3cc3300fccc3f0f03803030330b3cc20c03830c3
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 24711845597
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008c0f1033c4ccf130cf0c031000c0033000cf000f1
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0330c3cc3cf30c30c3cc038330eccc3b30c3
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 24775853217
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034c0f100fc4c3f1c03c0c031000c30030003c000f1
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc33830c3cc30f300e30c3730020c03830ce
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 24775893217
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c02003c4030dcc008cc31000c00c30300c4c331
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f30cc03f330fc3c0ecc30b3cc20c03830c3
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 24775973217
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4c33d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c3300fc33ce0c3383cce0ff38cffdcc008c3fd333f403fd03ff4300e
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 24839845217
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xe3c08cc20c0b002300b302c3c733103c703100c00310cc4002
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff0c3330f03f300c003c00f30e303830e3c380c3
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 25031845237
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c30303033031
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3303bc0e03cccf3
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 25031845257
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f33cc0f3c3cfcf330080f1c3c7c0c00c0c0cc0c4c0e
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 25031845337
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff30020c03830f33c030c031000c0000c0c03000f1
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 25031845377
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccf300fc0f3c038c0ec3ccc0203c70f100c40303033c0cc0c400e
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 25095853217
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c7cf130340f100c3030c0c70f1
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3303bc0e03cccf3
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 25159845217
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccf303cf0f3f3ccc0230380f100c3031c3c7c0e
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 25351845237
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff30020c03830f300f30c031000c0000c0033000f1
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 25415893217
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c43f30cccc00f30cfcc33c3000cc33030000c030300f0c03330
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334cf0d33034c30d00334ccf130fc4c0f133cc400f1033c4c00d
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ecf038300ecf30b33c2cc03b3302cfc0b300200f34c3cdcf00b30c2
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03f0f3cf3cf3330ff3cce0c3cf3f0eccc383f0ecc33b30f3
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 25415973217
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c40ff1303f43ff0000c033f003fc0c031
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc3fce0c3cc300e03ff4cffdcc00833ce
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 25479893217
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10fd000089901500000a0400000032810000dc4ca04b5419b89a80000000060000019b89a8015066e26a2b5419b89a8
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d500335f86a8500cdc5d01500335f8400500cdc5d016adc4ea84b5ab713aa1ad6adc4ea84a8500cdc5d
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728840865) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5419b753eaa1e001b4d805419b753e2d5066dd4f800019b75162a0a0000c09fa88000302000a0001038a878006d36
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa1e0336fad0fd00066c72a1e0336fac0540006697016a66e1138b5a99b844ead6a66e113800280cdba3
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698057806) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977486919649) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x337003340030000), (unpackWindows 11 3 5 0x87eab5a96b5016b543ca87d6a82d5002a00028000), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728840865) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698057806) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977486919649) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 25479973217
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f400f103fc400fd03fc03ff0000c003f00cfc0c031
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0cf383fce0c3cc300e03ff4cffdcc00803ce
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 1032173297
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c3c300c00c3c3003c3031
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33bccdffc700d3334c32
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 392173397
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003cc00c300ecc33730320000cc031003c4000c000c0f0303003030cd
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1032173397
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc4c0f100fc4c03103330cccc003c400ccc33c0c00cc03c00030c00c0f030033c0c0cc
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333300ccc33330c0cc3ccecf33b30330c338300ecc03b30cd30c3430cdcc0cb30ce
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1160173397
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce30ccc0e3334c3203380f1c3c700c00c3c30c0c400d
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 392173597
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f1300f0033c000c0f03000cc0c33c
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3cf30c30c3cc30c0cc3cc038330ecc33730320c03b330e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 456173597
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c703c00c3c3003c3031
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc0e3338ccdc03430dcc34c32
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 520173597
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc38cc330c8c0e0c380f1c3c703c00c3c30c0c4ccd
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1032173597
noncomputable def c1082tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03c0ffc33ff0c00f333f0000c0f0300cfc00ff0
noncomputable def c1082tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4cffc300c40ffc00ff303fc30ff30ffc
noncomputable def c1082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c1082tll c1082tlr
noncomputable def c1082trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce33f3730320c038c3cd3033430cdcc3340fcd
noncomputable def c1082trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffccc3f3303cc30f3cc3cc0ff3
noncomputable def c1082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1082trl c1082trr
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1082t⟩
theorem c1082tll_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tll.values = true := by
  decide +kernel
theorem c1082tlr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tlr.values = true := by
  decide +kernel
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c1082tll c1082tlr (by decide +kernel) c1082tll_closed c1082tlr_closed
theorem c1082trl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082trl.values = true := by
  decide +kernel
theorem c1082trr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082trr.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1082trl c1082trr (by decide +kernel) c1082trl_closed c1082trr_closed
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1096173597
noncomputable def c1083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031c3f03fccff303c00c3c3000f00fc
noncomputable def c1083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333700dc334ff1c3c43f1cfc7ff1
noncomputable def c1083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1083tll c1083tlr
noncomputable def c1083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef33bfcd0f373cd3f34c32
noncomputable def c1083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c1083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1083trl c1083trr
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tll_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tll.values = true := by
  decide +kernel
theorem c1083tlr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tlr.values = true := by
  decide +kernel
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1083tll c1083tlr (by decide +kernel) c1083tll_closed c1083tlr_closed
theorem c1083trl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083trl.values = true := by
  decide +kernel
theorem c1083trr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083trr.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1083trl c1083trr (by decide +kernel) c1083trl_closed c1083trr_closed
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 6152197217
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c303100c3c3003c00f1
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce00ccc32c034ccdf334c0e
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 20552197217
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3800300fc0ff
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 20616197217
noncomputable def c1086tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1086tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dcfc4ff1ffc70f100c703103c43f1
noncomputable def c1086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1086tll c1086tlr
noncomputable def c1086trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcceff34c32303b3cd3337ccd0f34fcd
noncomputable def c1086trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1086trl c1086trr
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tll_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tll.values = true := by
  decide +kernel
theorem c1086tlr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tlr.values = true := by
  decide +kernel
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1086tll c1086tlr (by decide +kernel) c1086tll_closed c1086tlr_closed
theorem c1086trl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086trl.values = true := by
  decide +kernel
theorem c1086trr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086trr.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1086trl c1086trr (by decide +kernel) c1086trl_closed c1086trr_closed
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 20680197217
noncomputable def c1087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1087tll c1087tlr
noncomputable def c1087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333803230c8c0ecf34fcd3337ccd0f37fcd
noncomputable def c1087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1087trl c1087trr
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tll_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tll.values = true := by
  decide +kernel
theorem c1087tlr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tlr.values = true := by
  decide +kernel
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1087tll c1087tlr (by decide +kernel) c1087tll_closed c1087tlr_closed
theorem c1087trl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trl.values = true := by
  decide +kernel
theorem c1087trr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trr.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1087trl c1087trr (by decide +kernel) c1087trl_closed c1087trr_closed
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 20744197217
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3800300fc0ff
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 20872197217
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c3030f0c0cf0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc7ff133c7cf1c0c40f1c3c43f1
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c32303bc0ecf34fcd3337ccd0f37fcd
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 20936197217
noncomputable def c1090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dcfc4ff1ffc70f100c703103c43f1
noncomputable def c1090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1090tll c1090tlr
noncomputable def c1090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcceff34c32303b3cd3337ccd0f34fcd
noncomputable def c1090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1090trl c1090trr
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tll_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tll.values = true := by
  decide +kernel
theorem c1090tlr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tlr.values = true := by
  decide +kernel
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1090tll c1090tlr (by decide +kernel) c1090tll_closed c1090tlr_closed
theorem c1090trl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trl.values = true := by
  decide +kernel
theorem c1090trr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trr.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1090trl c1090trr (by decide +kernel) c1090trl_closed c1090trr_closed
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 21000197217
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337ff1c0340cd0fc73f1c0c40f1c3c4ff1
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1091tll c1091tlr
noncomputable def c1091trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333b03230c8c0e3f37fcdf3343cdcf34032
noncomputable def c1091trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1091trl c1091trr
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091trl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trl.values = true := by
  decide +kernel
theorem c1091trr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trr.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1091trl c1091trr (by decide +kernel) c1091trl_closed c1091trr_closed
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 21192197217
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcceff34c32303b3cd3337ccd0f34fcd
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce00cf03f
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 21256197217
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f130c40f1c3c73f1
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30cbc323038fcdf3343cdcf37fcd
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce00cf03f
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 21320197217
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21384197217
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc700dc3373f103c70f10fc4ff1
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef33bfcd0f373cd3f34c32
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f00ccc33f0cf03f
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 21512197217
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1096tll c1096tlr
noncomputable def c1096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trl.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trr.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 21576197217
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 23048197537
noncomputable def c1098tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fc0c3f33ff0cc0f0f03cccfc00ff0000c0f0300cfc03ff0
noncomputable def c1098tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffccfff0c031ccff00ffc00ff0c3fc0cff0cffc
noncomputable def c1098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1098tll c1098tlr
noncomputable def c1098trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f203fc8c0f20c3cb30f203f34cfcd0c33730cd30f373032
noncomputable def c1098trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ffc03ffc0ffc0fffc00fcc03f0c03833ce0ff3b00ff
noncomputable def c1098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1098trl c1098trr
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1098t⟩
theorem c1098tll_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tll.values = true := by
  decide +kernel
theorem c1098tlr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tlr.values = true := by
  decide +kernel
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1098tll c1098tlr (by decide +kernel) c1098tll_closed c1098tlr_closed
theorem c1098trl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098trl.values = true := by
  decide +kernel
theorem c1098trr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098trr.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1098trl c1098trr (by decide +kernel) c1098trl_closed c1098trr_closed
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 23048197597
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c83cd30c80cd03c70f13337ffcf3f0ffcf0f0030f0c0c3c33f3031
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ffc3ff03f03fccffcf38c0e0f3b3f233c83f23fc803f
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 24840197217
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330f03f303830ecc3b0f1333703100c3c3003c4c32
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 25416197217
noncomputable def c1101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3f37fcd30c83cdc334ccdf3373cd
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1101tll c1101tlr
noncomputable def c1101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3cccf3f3cc033f338fceff380f3
noncomputable def c1101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3fcfff300fc0ff
noncomputable def c1101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1101trl c1101trr
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tll.values = true := by
  decide +kernel
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tlr.values = true := by
  decide +kernel
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101trl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101trl.values = true := by
  decide +kernel
theorem c1101trr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101trr.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1101trl c1101trr (by decide +kernel) c1101trl_closed c1101trr_closed
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 72213297
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cc32c3c4ccd303b30cc0c400c00c3c300c300f1
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 136213297
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f0cc0c40f10c3330c00c3030f0c0f0c
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3303bc0e030fccdf3c400d3334c32
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 200213297
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e030cc32c3c4ccd0038031c0c430c00c3c30cc300f1
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 392213297
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f1033c400f1f0c30c031303c7c33000c300330000c0f03030cc0c30c
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c030cf30ecc038330efcc3b30cdcc0cbfcf1cf3c4fcf10c334300e
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 456213297
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7c31c0c4c310cc730c3c33c0c00c3c300c33f0c
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3f3c8c0ec00cc32f0c8ccd03c70f1f334cf2
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 520213297
noncomputable def c1107tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa600232a005500767142aa600232a0000433018000000000601453800018054ce00006000005b30180
noncomputable def c1107tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa76cc32a0002db30ca82aa76cc32a0aa9c330ca82aa68cc32a26a9a330ca8000b0cc32a26a9c330ca8
noncomputable def c1107tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707988648) c1107tlll c1107tllr
noncomputable def c1107tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca066a68003dd001540000a05535007674c2aa63ddb2a26a98f76ca8015401d9d30aa68003dd0
noncomputable def c1107tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15401eecd66a98003b1d54d40002684aa28003b1d54d4000103400066198150001bb66054aa98003b1d
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106967681) c1107tlrl c1107tlrr
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687303848) c1107tll c1107tlr
noncomputable def c1107trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54d404661355356ed99c10154046613553566199c10154046670553501199c1015598667040556ed99c1
noncomputable def c1107trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa8cc143a6a98000382000a0001439535007b9d954d598661340556ed984d54d5bb66134aa28000382
noncomputable def c1107trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22924073037) c1107trll c1107trlr
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9a9c000e96e6a9800356e2a9c000e96caa98f765662aa76cc159a6a9db305669aa63dd9598aa9c3305662aa68cc159a6a9a3305662aa60021598002db3050e015401d1ae953500746ba9aa6002159a6a9c330566
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741541134) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336597301) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ef76ce61902323ddad984330466000200018000), (unpackWindows 7 3 5 0x1354caa9aa6a015455140028000), c1107t⟩
theorem c1107tlll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlll.values = true := by
  decide +kernel
theorem c1107tllr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tllr.values = true := by
  decide +kernel
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707988648) c1107tlll c1107tllr (by decide +kernel) c1107tlll_closed c1107tllr_closed
theorem c1107tlrl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrl.values = true := by
  decide +kernel
theorem c1107tlrr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrr.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106967681) c1107tlrl c1107tlrr (by decide +kernel) c1107tlrl_closed c1107tlrr_closed
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687303848) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trll.values = true := by
  decide +kernel
theorem c1107trlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trlr.values = true := by
  decide +kernel
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22924073037) c1107trll c1107trlr (by decide +kernel) c1107trll_closed c1107trlr_closed
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741541134) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336597301) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
