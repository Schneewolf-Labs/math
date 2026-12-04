import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c830M : Machine 4 := unpackMachine4 14339175497
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3cfc0ff3c3c00c3c3030f0cfc
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cfdfff00f1c3c7cfd
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c830tll c830tlr
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3f3f0ffc30f0c003c00fc03cf0c0ff
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 14339183497
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x103dbf77400000653820001b7ef2851788003db5022e01edf16f1a807b9bc022fb7ee392b3a800058c00000000602f168000180022e000e2500000003281
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23598003aef45e23dbebbd178800068f00100196e7c0043f79b9f9d56000100c0000ca74034210000100d6840000403aad0000100c0006f27403
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66556802) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b7ec03dbf791ede01940018000), (unpackWindows 11 3 5 0x45eb3ade358d668bc6755d5685a1084200040000), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66556802) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 14339047537
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f203c43f10f0ccfc0ff0c3c00c03f003f0ffc
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 14342247577
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff03380f20fc83ce3ff0cfc0ff0c3c00c003c03f00f1
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 14358247577
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3ce0fc80ce0f0ccfc3ff0c3c00c03303cf00f1
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 14361447577
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f383f203383c303c4ffc0cc4f3c00c0c3c33f00f2
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 14374247577
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0fe0ff83c33ff00f100c0c3c33f03f2
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 14380647577
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc320fc8c3e33f0ffc00c0c3cf0f00f1
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0ff33ffcff3ffbffe33fbcfe0ff83c3
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 14390247577
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3fe0fc80fe0f0cffc03c4c3c00c03f033f03f1
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 14393447577
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03f83fe0f0c0f10fc4cfc00c0c3c3ff03f2
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 14396647577
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0fe0ff83c33ff00f100c0c3c33f03f2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 14399847577
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0fe0ff83c33ff00f100c0c3c33f03f2
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 14339047597
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc83c303fcffc00c0c3c33f00f1
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 15619055237
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f20cf3430cdcc33733cdc03c4c0cc003c7000c000c3003030030c0f1
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fff33ffcc3ff00fff03ff03ffccfc30ff0c0fc30cfcb33f2c3f0f3fc3
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 15619055297
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2cc33403f2c0fcb00f1000c0c00c003c430cd
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ffcff0c03ffc0ffccfc3c000c0fc3c3f0c3fc3
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 15619055337
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc30cd00fc80fc33003000f1000c030300003000cd
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 15619055397
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c000c03f2c0fc8c3f2c03c430cd000c0c00c003c730cd
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fff3fc300fff03ffc3f0ccfc30c00f300303f0c3fc3
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 15619055437
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033430cdc03c400cdc0337003c300f33030000c03030000f000f1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ff30ffc3fc3cff0c03ff03f0f0fc300fcb03f230fc8cfc3
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 15619055497
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f2c0fc8c3f2c03c430cd000c0c03c003c730cd
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fff3fc300fff03ffc3f0ccfc33000f300303f0c3fc3
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 15619055537
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff00ffc003f0c0fc00ff00ff00ffc003f0000c030f00cfc0c03c
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00fc80ff203f0c33cd03f3430cd003c40ff100f343fcd
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 15619055577
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc03f203f0c30cd000c0c03c003c430f2
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 15619063217
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf370cd30340cd33370f1003703100c003103c700d
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcf0cfc3c3ff3f23fc8cf203cb0f20fc83c3
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 15638271217
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c313cc40f10cc333000c303030c0f30
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8fcdc0cb33203370cd3fc4c0d3c34ccd
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf380cec3383cec03830ecfc8ff2003b30e
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03f0f0f3c33f0f33f
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 15654271217
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f23033430cdcc33700f1003373030000c03030003c700cd
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ff30ffc3fc3cff0c03ff03f0f0fc3000fb003e300f8cfc3
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 15670271217
noncomputable def c854tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c73f000c0cf00fc0ff0
noncomputable def c854tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb3cd3f34ccdcfc4ff130343cd
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c854tll c854tlr
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fcf0cfc303fccc30ffb3fe03fb3f23fcb03ec3f83c3
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c854t⟩
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tll.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tlr.values = true := by
  decide +kernel
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 15638279217
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f1c3c4cf13cc0c3100c0330ccc0f31
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce0fcb3f23fc8ccd3c340cdc334fcd
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cc0c0c3c30f0030f3b3ce000c303
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3f0c03fc0ff33f
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 15670279217
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb3cd3f34ccd3fc4c0d0f343f103c70f13fc00300fc33f030c73f1
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff3c33f0c0ffc00f3fe000f0fe3fc80fe0ff83c3
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 15619095237
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8ccd3f343c30fc430c03c43f000c00f00030c0d
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 15619095257
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8fcd03c83c330340f10fc430c00c000c00c4ccd
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 15619095337
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3f343f20f0cc0d3c3430c00c000c03c4ccd
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 15619095357
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8fcd03c83c33c340f1303430c00c000c00c4ccd
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 15619095437
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc83c303fc3cd3c340cd3334fcd
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 15619095477
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8cf20fc83c33f34c0d333433c00c003c03c4c32
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 15619095537
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8ccd3f343c330340f10fc403c00c00f00cf0f0d
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 15619095557
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3f343f20f0cc0d3c3433c00c003c03c4ccd
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 15619095577
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f23f340f20f0cc0d3c3433c00c003c03c4ccd
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 15619103217
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8fcd03c83c33c34c0d0c340f100c00310034ccd
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 15622311217
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0c383f200383c333343f130343f000c00f003c4fcd
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 15619135257
noncomputable def c868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f4c3d03c70f1c0f40fd
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c868tll c868tlr
noncomputable def c868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfc8ff2ffcbcf23ff7ffd33c83f2
noncomputable def c868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3f0ffc303fc3ff
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c868t⟩
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tll.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tlr.values = true := by
  decide +kernel
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868trl.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868trr.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 15619135297
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f2cc3f403f2c0fcb00f1000c0f00c003c430fd
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff3ff0c03ffc0fff0fc3c000fc00303f0fcfc3
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 2) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 15619135337
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f20f0c0ff3cf4cfdff300f130f4ffd
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 15619135357
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fcffd3cf4cfd0fc80f1f333fccffc0030f0c3cf0f030c3d
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 15619135437
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fcbcfd3ff43c330f7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 15619135477
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3c3fff0ff00fcbf0fdfc0c80fc30c3f400f1fc0f4f03c000c3f030fc0f0f0fd
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 15619135497
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f2c0fcbc3f2c03c430fd000c0f03c003c730fd
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fffffc300fff03ffc3f0fcfc3f000ff00303f0cffc3
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 15619135537
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fcffd0fc4c3d33f43f2
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 15619135557
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f233f4ffd0f0fffc03c7c3c00c3c30f3f0c3d
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 15619135597
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfdf3f3ffc00c3c30f0f00f1
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fffff43f20f0ccff
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 15654351217
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc300ffc03f23c0fbf03e0c3f4f0fd000c3f030003c7f0fd
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 15619175237
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43f20f0c0f130f40cc00c000c0f30cfd
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 15619175257
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f10fc40cc00c00f00fc03cc
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fcffd03f4cfd0ff43f2
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 15619175337
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f233f4ffd0f0c0f130f40cc00c03300f30f3d
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 15619175357
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8ffd03c83c33cf40f130f43cc00c00cc0cc4cfd
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 15619175437
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc83c303ffcfd03c4c3d33f4ffd
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 15619175457
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0fc83c303c4c3d00c00fc0ff0cfd
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 15619175537
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f233f4ffd0f0c0f10fc40fc00c03f00ff0c3d
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 15619175557
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43f20f0c3f130f43fc00c00fc03c4cfd
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 15619175577
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0fc83c303c4c3d00c00fc0ff0cfd
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 15619175597
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0fc83c303c4c3d00c00fc0ff0cfd
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 15619183217
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43f20f0c0fd33f43f100c00f130f43fd
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 15619199217
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc83c303fccfd00c00f130f4ffd
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 16902247457
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc800cec03c403f2c0fc83031cc0c7003c000c0003c300f000f1
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ff30ffc3fc3cff0c03ff03f0f0fc33033830cecc338cfc3
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 16905495217
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc340cdc3c73f1c037031ccc433000c0c303cc00f1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccce3f383c33fc8c0ecf34cf20fc8f0e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 16905575217
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c43f1c0f4ff000c0cf00fc3031
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f383c303fcc0ecff4cf20fc8cce
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 16934247237
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7f0cc003c7c0f1f0030f00c000c30030f00c0f0cc
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc0fc300ffc3fff0cff8f3fe3cfcbf3f20c3fbf3fe
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 16934247257
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffc0fc33c3fbf0fe00ffc03f23c3cbf0f2f00c400303c033f00c003c430fe
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 16934247297
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fec0fcbc3f20c3fb00f1000c0f00c003c403f2
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff3ff0c03ffc0fff0fc3c000fc00303f0fcfc3
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 16934247337
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00fc830fe03f0cf00c000c0000c0c03000f1
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 16934247457
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc300ffc30fe3c3fbf0fefc0c400f1000c0f03cfc0f003f2
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 16934247497
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f20c3fb30fec03c403f2000c0f03c003c703f2
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fffffc300fff03ffc3f0fcfc3f000ff00303f0cffc3
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 16934247537
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff033fc3cff00ffc0c3f0f0fc000c00ff03c0f003fc
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3ffe03f0c03ff03fc830fe003c40ff100fc833fe
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 16934247577
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3ff0c3f80fc3003c400303c0f003f2
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 707047237
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f100fc8f3ccfcf3000f1f033033cc000c3000c3033333cc
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff330fcbc3f203fcfcff3
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 1987055257
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33400dc0340f1ff30031c3c73ccf3303ccc33003000300cc3330fcc
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3fff2cfc8ff2c3c83cdcf340f20fc83f3
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 3267055257
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdc0340cdc3c403103c400d3f33ccc0f300cc00c000c3333fcc
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfffcf3f33fcc3cfffcb3f23fcb0f2cf340f20fc83f3
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 5827055257
noncomputable def c905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c0c300030ccc
noncomputable def c905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f3700d03c70f100340cd
noncomputable def c905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c905tll c905tlr
noncomputable def c905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc0330fccff2c3c83f2cfcbff2
noncomputable def c905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcc00f033c3cf
noncomputable def c905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c905trl c905trr
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tll_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tll.values = true := by
  decide +kernel
theorem c905tlr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tlr.values = true := by
  decide +kernel
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c905tll c905tlr (by decide +kernel) c905tll_closed c905tlr_closed
theorem c905trl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trl.values = true := by
  decide +kernel
theorem c905trr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trr.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c905trl c905trr (by decide +kernel) c905trl_closed c905trr_closed
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 8387055257
noncomputable def c906tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85b137e94d2b6c4dfa534003137e94d21684dfa534ada137e94d136c4dfa53400120196c72168000050c4da137e94300004dfa18000000000602b6800001804da00001430004e865b1c
noncomputable def c906tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4da137e9b621684dfa6d8adab37f6cf136acdfdb3c85ab37f6cf0004cdfa6d8adaba6cecf136ae9b3b3c85aba6cecf2b680073b3c85aa0016cf2b6a8005b3cada1a6cecf000acdfdb3c
noncomputable def c906tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334258457404) c906tlll c906tllr
noncomputable def c906tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb56c000e70409b3f4d9c10000fd3709409b0003815026cfd0e05415b00039c10000fd0ca06d0500002810000000ca0616acdfa6d8002b37e9b6136acdfa6d8adab37e9b62d5b0000815
noncomputable def c906tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb61439bfba6d05366fee9b41439bfba415b3f4dc55b56cfd371541850e6fee9026cfd37156d5b3f4d84d0000fd37156d0b000384d056cfd36706d5b3f4d9c1b42cfd36136d0b3f4dc55
noncomputable def c906tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095395621313) c906tlrl c906tlrr
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2982936553176) c906tll c906tlr
noncomputable def c906trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xada137f5ea800c4dfd7aa4da137f5eaa16800057aaada00015eaa1684dfd7aa0001a194e0ad5b366f87500000194e0ad5b0e6f875b614d9bfba415b0e6f875056cd9be1d536800057aa
noncomputable def c906trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85aba6cdf6ab6ae9b37da002ba6cdf6a16869b37daada1a6cdf6936ae9b37da0013a6cdf6a16a80737daadaa01cdf6800a80737da85b137f5eaab6c4dfd7aa4daa01cdf6936869b37da
noncomputable def c906trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334742865834) c906trll c906trlr
noncomputable def c906trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb56cfebeb0c0000e6fd57b42cfebeb0ed5b366fac3026cfebeb0c15b3fafac3b42cd9beb0ed5b00afac3026cd9beb0ed0b00afac30000d9bf49c09b00afac3056c02beb0c15b366fac3
noncomputable def c906trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15b3fafae3b56cfebeb8c09b3fafae3b56cd9bf55c0003fafae3b42cfebeb8c09b366fd57b42cd9bf55ed5b0e6fd57b42c39bf55c15b0e6fd570000d9bf55c15b366fd57
noncomputable def c906trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41622633815) c906trrl c906trrr
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13268099) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104478473961) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4dfd9bf5a6cc039b66f1cdefd374328065000afd0c0018000), (unpackWindows 17 3 5 0x56d885b09b6000c5ab6056d685809b56d585aa9b5400ad6d085a09b400048000), c906t⟩
theorem c906tlll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlll.values = true := by
  decide +kernel
theorem c906tllr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tllr.values = true := by
  decide +kernel
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334258457404) c906tlll c906tllr (by decide +kernel) c906tlll_closed c906tllr_closed
theorem c906tlrl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlrl.values = true := by
  decide +kernel
theorem c906tlrr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlrr.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095395621313) c906tlrl c906tlrr (by decide +kernel) c906tlrl_closed c906tlrr_closed
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2982936553176) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trll.values = true := by
  decide +kernel
theorem c906trlr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trlr.values = true := by
  decide +kernel
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334742865834) c906trll c906trlr (by decide +kernel) c906trll_closed c906trlr_closed
theorem c906trrl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trrl.values = true := by
  decide +kernel
theorem c906trrr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trrr.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41622633815) c906trrl c906trrr (by decide +kernel) c906trrl_closed c906trrr_closed
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13268099) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104478473961) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 10947055257
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9a36cdcd9a4e8000e2e409a0e2dcd9a4e80001c568e500002810000000ca0409a0003715001396da870004c5b6a1c001366da871347000050c000000006027470000180001201968713498005a34
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9a0e2db4f0000dcb6c9c09a00ad9bb0000db1d20c004e5b96d20000329d20c00036cdb27001316e5b4934980716d2001316d9b4800065b638200000194e0800059b63824d1c0015aa8004d9b96d2
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41396919513) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x32dcd9b98b7396dacdb45b600e2dcb5b668e2d00ca00140018000), (unpackWindows 6 3 5 0x293a01344d269a380048000), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 2) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41396919513) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 12227055257
noncomputable def c908tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c908tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33330c033300c3fc3ff0003030c
noncomputable def c908tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c908tlll c908tllr
noncomputable def c908tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40310cc4fccf3303cccf33fcc
noncomputable def c908tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d033700d0fc73f1003430d
noncomputable def c908tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c908tlrl c908tlrr
noncomputable def c908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c908tll c908tlr
noncomputable def c908trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3c8fcdf3343cdcf37fcd
noncomputable def c908trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfc330ccf0333fcbff200ccc33
noncomputable def c908trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c908trll c908trlr
noncomputable def c908trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03cff3fccc3f3cfcfff3
noncomputable def c908trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3ff0f0c3f30f3c3c3cf
noncomputable def c908trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c908trrl c908trrr
noncomputable def c908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c908trl c908trr
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908tlll_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tlll.values = true := by
  decide +kernel
theorem c908tllr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tllr.values = true := by
  decide +kernel
theorem c908tll_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c908tlll c908tllr (by decide +kernel) c908tlll_closed c908tllr_closed
theorem c908tlrl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tlrl.values = true := by
  decide +kernel
theorem c908tlrr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tlrr.values = true := by
  decide +kernel
theorem c908tlr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c908tlrl c908tlrr (by decide +kernel) c908tlrl_closed c908tlrr_closed
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c908tll c908tlr (by decide +kernel) c908tll_closed c908tlr_closed
theorem c908trll_closed : every (GhostNGram.checkLocal c908M c908S 1) c908trll.values = true := by
  decide +kernel
theorem c908trlr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908trlr.values = true := by
  decide +kernel
theorem c908trl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c908trll c908trlr (by decide +kernel) c908trll_closed c908trlr_closed
theorem c908trrl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908trrl.values = true := by
  decide +kernel
theorem c908trrr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908trrr.values = true := by
  decide +kernel
theorem c908trr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c908trrl c908trrr (by decide +kernel) c908trrl_closed c908trrr_closed
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c908trl c908trr (by decide +kernel) c908trl_closed c908trr_closed
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 14787055257
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdc0340cdc3c403103c400d3f33ccc0f300cc00c000c3333fcc
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffffcf3f33fcc3ffffcb3f23fcb0f2cf340f20fc83f3
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 16067055257
noncomputable def c910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3333ccc0f300cc00c000cc0330cc
noncomputable def c910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc0340cdc3370f1ff3003103c400d
noncomputable def c910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c910tll c910tlr
noncomputable def c910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c83f2cfcbfcd0f373cd3f340f2
noncomputable def c910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c910trl c910trr
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tll_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tll.values = true := by
  decide +kernel
theorem c910tlr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tlr.values = true := by
  decide +kernel
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c910tll c910tlr (by decide +kernel) c910tll_closed c910tlr_closed
theorem c910trl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910trl.values = true := by
  decide +kernel
theorem c910trr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910trr.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c910trl c910trr (by decide +kernel) c910trl_closed c910trr_closed
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 18627055257
noncomputable def c911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3333ccc0f3300c00c3c3000300cc
noncomputable def c911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd333400d00c40f1c3c700d
noncomputable def c911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c911tll c911tlr
noncomputable def c911trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fcbff2f0cc3f2cf340f2c3cb3f2
noncomputable def c911trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3fcfff3f0ffcff
noncomputable def c911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c911trl c911trr
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tll_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tll.values = true := by
  decide +kernel
theorem c911tlr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tlr.values = true := by
  decide +kernel
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c911tll c911tlr (by decide +kernel) c911tll_closed c911tlr_closed
theorem c911trl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911trl.values = true := by
  decide +kernel
theorem c911trr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911trr.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c911trl c911trr (by decide +kernel) c911trl_closed c911trr_closed
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 21187055257
noncomputable def c912tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3137ed4d00048065b1c0013b196c72b684dfb5344da00001433968000050c00000000602b680000180000137ec6013684dfb50c
noncomputable def c912tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadabb6cecf30ae0073b3c002bb6cecf136aedb3b3cadaa0016cf396a8005b3cadb137ed4d396c4dfb5344daa0016cf20ae0073b3c
noncomputable def c912tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334742857012) c912tlll c912tllr
noncomputable def c912tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfd8ca070ae4dfb6d8b4140000a040000003281adab37edb6396acdfb6d8001337edb6000acdfb6d84dab37edb620ae4dfb6d8
noncomputable def c912tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26cfdb715415b3f6d84db56cfdb61340003f6dc55056c000e706d5b00039c1026c000e05409b3f638150000fdb70955cb000384d
noncomputable def c912tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3116804081685) c912tlrl c912tlrr
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3945713580860) c912tll c912tlr
noncomputable def c912trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b194e081853f6d9f1b614fdb67c40000065382061439bf9b6d850e6fe6db56cfdb71555cb3f6dc55b41439bf9b6d053f6d9f1
noncomputable def c912trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a01cdf6936c6db37aaadb1b6cdeab96c6db37aaada1b6cdeab9686db37aaada00015eab96800057aa4da1b6cdea800c6db37aa
noncomputable def c912trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1333587367850) c912trll c912trlr
noncomputable def c912trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb56cd9beb0d5cb00afac3026cd9beb0c15b366fac3026c02beb0c15b00afac3adaa01cdf6b96a80737da0000329d20ed5b00afac3
noncomputable def c912trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x572cd9beb8c09b366fae3056cd9beb8ed5b366fae3b56c39bf75d5cb0e6fdd7000039bf75c09b0e6fdd7056c39bf75c000366fae3
noncomputable def c912trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497658489539) c912trrl c912trrr
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334258907098) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93213613141) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137ef6d980731cdefdb76328065000afd8c0018000), (unpackWindows 22 3 5 0x30ae415ce5b15b6136c0018572d6ad815b0136e5ab5b5536a8015e5a15b413685b0a061568280048000), c912t⟩
theorem c912tlll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlll.values = true := by
  decide +kernel
theorem c912tllr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tllr.values = true := by
  decide +kernel
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334742857012) c912tlll c912tllr (by decide +kernel) c912tlll_closed c912tllr_closed
theorem c912tlrl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlrl.values = true := by
  decide +kernel
theorem c912tlrr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlrr.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3116804081685) c912tlrl c912tlrr (by decide +kernel) c912tlrl_closed c912tlrr_closed
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3945713580860) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trll.values = true := by
  decide +kernel
theorem c912trlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trlr.values = true := by
  decide +kernel
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1333587367850) c912trll c912trlr (by decide +kernel) c912trll_closed c912trlr_closed
theorem c912trrl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trrl.values = true := by
  decide +kernel
theorem c912trrr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trrr.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497658489539) c912trrl c912trrr (by decide +kernel) c912trrl_closed c912trrr_closed
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334258907098) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93213613141) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 23747055257
noncomputable def c913tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d2600168d0004c5b7a1c001376de873147000050c0000000060274700001804d1c00014300048065a1c
noncomputable def c913tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d3116de8d3149c5b7a344d3116de8d1349c5b7a344d3001c68d274c0071a34c53001c68d2749c5b7a34
noncomputable def c913tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386984389172) c913tlll c913tllr
noncomputable def c913tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0714c5db7a34a3940000a0534c5db7a344d2776de8d2749ddb7a34c52776de8d274c5db7a34
noncomputable def c913tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa4e8dbb717698a0e2dc5d0268dbb717409a0e2dc5d0268000dc5693a00038b9a628000dd1693a0e2dc5d
noncomputable def c913tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833067804437) c913tlrl c913tlrr
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3387728558644) c913tll c913tlr
noncomputable def c913trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1316ddb4a74980716d2c52601c5b4b14700056aa00000194e080005db73824d1c0015aa934980716d2
noncomputable def c913trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d2776ddb48004ddb76d24d2776ddb4a74c45b76d29d2716ddb4b149c5b76d24d3116ddb4b14c45b76d2
noncomputable def c913trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325473167058) c913trll c913trlr
noncomputable def c913trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa62802b66ec00036edba7026802b66ec0000ca74834d3176ddb4a74c5db76d2c53176ddb4800036e7483
noncomputable def c913trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa628dbb678c09a36ed9e3a4e8dbb678e93a36edbcfa4e838b6f3e98a0e2dbcf0268dbb6f3e98a36edbcf
noncomputable def c913trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41353927631) c913trrl c913trrr
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3387082634962) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854600236125) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5db78b6e01c5b768e2d00ca00140018000), (unpackWindows 13 3 5 0x62989d309a6298a527402698a4e749a693c51c9a380048000), c913t⟩
theorem c913tlll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlll.values = true := by
  decide +kernel
theorem c913tllr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tllr.values = true := by
  decide +kernel
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386984389172) c913tlll c913tllr (by decide +kernel) c913tlll_closed c913tllr_closed
theorem c913tlrl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlrl.values = true := by
  decide +kernel
theorem c913tlrr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlrr.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833067804437) c913tlrl c913tlrr (by decide +kernel) c913tlrl_closed c913tlrr_closed
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3387728558644) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trll.values = true := by
  decide +kernel
theorem c913trlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trlr.values = true := by
  decide +kernel
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325473167058) c913trll c913trlr (by decide +kernel) c913trll_closed c913trlr_closed
theorem c913trrl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trrl.values = true := by
  decide +kernel
theorem c913trrr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trrr.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41353927631) c913trrl c913trrr (by decide +kernel) c913trrl_closed c913trrr_closed
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3387082634962) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854600236125) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 25027055257
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdc0340cdc3c403103c400d3f33ccc0f300cc00c000c3333fcc
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffffcf3f33fcc3ffffcb3f23fcb0f2cf340f20fc83f3
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
