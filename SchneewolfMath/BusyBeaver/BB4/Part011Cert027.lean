import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c843M : Machine 4 := unpackMachine4 21326713207
noncomputable def c843tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x13000a76db5837cd00002a9d0000400002aad00000000022014e60d00abdb78ce60d00abdb7803e0d00002a9d4e60d00053b780000f00abdb400260d00053b786f9a70000010000000000001007c1a7000001000008b00000100ce60d00053b78
noncomputable def c843tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x13900a7686e0273900a7686ece60d00002f4e000040000058a4e60d00002f4e0000f0000285603e0d00000382ce730157b6db500000157b6dbd02730157b6db54e73000a76db5ce73000a76db54e730157b6db5837cd00000382
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 43087122886069) c843tll c843tlr
noncomputable def c843trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x13914edbcc3cc1be00055eb70000914edbcc30000000055793001f00000068bcc1be0000068b001f000055eb7ce60d00055f76ce739157b686e0260d00055f7602739157b686ece73900a7686e00009157b686e4e739157b686e00000af6db483
noncomputable def c843trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x4e73000abd6dbce73000abd6dbce730000536db02730000536db4e730000536db0013000abd6db4c1be000029d74e739af6dbcc3ce739af6dbcc300139af6dbcc34e73914edbcc3ce73914edbcc302739af6dbcc3cc1be000029d7
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 43126117743811) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1380131916965998) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xabd157b600a7600055000530000200000), (unpackWindows 19 4 5 0xcc1bece7394e7390273900139ce7304e73002730001f0001300000f837cdce60d4e60d03e0d0260d000090000400000), c843t⟩
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 3) c843tll.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 3) c843tlr.values = true := by
  decide +kernel
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 3) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 43087122886069) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 3) c843trl.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 3) c843trr.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 3) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 43126117743811) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 3) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1380131916965998) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 22606713207
noncomputable def c844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1ff043c13307cc1cf070010307c000000c0000070c1
noncomputable def c844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800e00c8c32c03b3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c844tll c844tlr
noncomputable def c844trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f300cf033c3cf3ce3f3bccec338cce0f3bfce
noncomputable def c844trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03ffff3cfccff300ff0ff
noncomputable def c844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c844trl c844trr
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c844t⟩
theorem c844tll_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tll.values = true := by
  decide +kernel
theorem c844tlr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tlr.values = true := by
  decide +kernel
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c844tll c844tlr (by decide +kernel) c844tll_closed c844tlr_closed
theorem c844trl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844trl.values = true := by
  decide +kernel
theorem c844trr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844trr.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c844trl c844trr (by decide +kernel) c844trl_closed c844trr_closed
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 25166713207
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403dc0f40010000c00f003001
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3bcce3f3bc0e00c8c323038cce
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 853113447
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf004001c004c01c0f0c3c0000c0000f3c3c
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc0ec0f4032c0cbc0e
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 8549113207
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1fc00cc0f3003000000c00f000f00
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03cc03230f433d3cf4332
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 11109113207
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc00004f000000c00f003f00
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cc3320cf4f3d00c8c3e
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 872313207
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3f0fb03230f80f3c0f7c0100f40010000c00c004032
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 22635513207
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8c3efff43fd3ff403230f43c100f7c000000c000007c3d
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 23915513207
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f03e000c8f032fc0c8003d3c0f7f00000000300000007f03d
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fff3fe003cc30ff00ff833fe0c3f8f0fefc3f8f3fe
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 25195513207
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbc3d00cbc32000403d0000c00f000c3d
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff03cc3f3f3f8ffefff80ff
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 11118713207
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fbf03e000cbf0320c0f8003d3c0f7f00000000300000007f03d
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3c3cff0f30c33ff033003cff33e0ccf8f33e3c0cc30f3
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 22638713207
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd00c83fd33f7cfd3ff7c3d00f4c3d00040003003c000f040fd
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fcfc3303cc3fe03f8cfe3ff8c3f
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 23918713207
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323c0f7f03d000c80001000003000fc000003d
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff003cc30ff3c3fff3fe00ff833fe3cff8f033
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 25198713207
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e33fbc3d00cbc32000403d0000c00f000c3d
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc0f30fcccff
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 885113267
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c0c3c300c00000c003c030c0
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4f0100f43013330001c007301
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e03cb0f200f8332ccf4032c0cb332
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3ccf3ef0f833eccfbf3e
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 891513227
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc333300c0000c0000300cc
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc803dc0f4001cf30fccff33001
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8c3ecfc8ff2ffcbc3e
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfffe0ffb3fe3ff80f3
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 891513247
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcb03dc3f73fd3f300010000c00333003d
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfffe03cccf3f3f83fef0f80fe33f8ffe
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 891513267
noncomputable def c860tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4fccff30ccc0000c00f033ccc
noncomputable def c860tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb03200f703d00c8cf2
noncomputable def c860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c860tll c860tlr
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cfffecff8ffe03cfcfec3f8cfef0fbff2c0f8c3e03f83fe
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tll_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tll.values = true := by
  decide +kernel
theorem c860tlr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tlr.values = true := by
  decide +kernel
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c860tll c860tlr (by decide +kernel) c860tll_closed c860tlr_closed
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 891513467
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc803d00c8ffc0000c0033f0001
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffefffbcfef0f80fe33f83fe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 8574713207
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f80320cc8f3e00f4cc000043000000c003c0033d
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 2177913207
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4c01f00400100030003003001
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303f0f300cb03203cccf3
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 4737913207
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33cc0f3c3cfcf300c803dc0f40010000c00c007032
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 8577913447
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf004001c004c01c0f0c3c0000c0000f3c3c
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3c0f4032c0cb0f3
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 8577913467
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x100f4cc0f30003c0c00f000000c00f003f00
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f30c83320cf4f3d00c8f32
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 11176313207
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032c004c010000c000007c01
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3c0f8c3ef0fb0f3
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 11179513207
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc0000403d3c03f000000c00f000cc0
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f0cc8f323cf403230c803e
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 17592313207
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fff40320ff4cfdf3f4ffdf0f403d30f7c000000c0000040fd
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fcfffe03cfcfef0f8cfe3ff8c3f
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 21377913447
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4303d3c0f40f010fff00001000f433fc0c3f003fc03f0000000c00003c0003f00ffc
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0cffc0fff0c3fc303f003fc03ff03fc8003200fc83ffd0cff4f3fd3fff400f3
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 23957113207
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03380320cc80f300f4cc000043000000c003c0033d
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 23979513207
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc0fbf032000c8f0320c0f8003d3c0f7f00000000300000007f03d
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff003cc303f0c3fc33fe3cffbf0fe0c3f8f0fe00ffbf3fe
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 1025913227
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0cf000c0c300cc00c0330000030003000f00
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4032) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf4f0100f703d30043013f30001c007301
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3f203cf0f303cb0f2c0c8332ccc83f2
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4032) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
