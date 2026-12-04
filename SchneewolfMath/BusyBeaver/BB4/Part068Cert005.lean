import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part068
noncomputable def c572M : Machine 4 := unpackMachine4 7718639467
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0203080fe00c4c31000300000f0c0d
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 8998639467
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0203080fe00c4c31000300000f0c0d
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 7718719467
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c40c31000f00c3c000c4c30030300cc0000000c00000c00ccc0
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0030800fe033f830020f0083c3d0ccc4303d0ccf43302
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 8998719467
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4331ccf0031c0c403cc0f33000003000c30033c
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf33080fec3f8f020308f3d3cc4c3d300b0c2
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 20518719467
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x64400026ca4a3630000154d2a15c000024240000000085010000137d81404a85d0000132519128009385f000000937d81819128055f34d00006000091140000000000800644a000002000001937d84450644a0137cd84
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x112a10004df7744a3400157e3d128d0005637e0064424df2989128d0004e37e0001800937cfc00060026cf4644a8400025d3800007d8146020063c00024db4000000214602006440000282912a100025d5e
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 179645597095253) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x24df4df6000150024c0013000080000), (unpackWindows 6 3 6 0x44a84019144a34644a000180000), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 179645597095253) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 9005031467
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe303c00230080c200c4c31000300000f000d
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 9005095467
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c433100c433cccf303100f30c033033000003000030303c
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03fb0c2330b0fe3c0b33d300b03d3cc403d0cf40c2
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 11948967467
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0c203f800300c4c31000300000f0c02
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 12012967467
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0c203f800300c4c31000300000f0c02
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 12588967467
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc00cf000fc303f0003c00000c00000300c03c
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00803310c00830313c3f3f0fc000c73031
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fbf03e003fb303e0c3080cc20c0f8f03e
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03cc00f0c03ff0330c0cf30333c0cc000f
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 14125103467
noncomputable def c582tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x6effad8ec00006023fd8eccd6f9000004200000647fad8ec000066ffad8ecbe5f3000004080000600002894be6aa00000100000000000010001a2a00000100019f300000408346f900000420
noncomputable def c582tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x22810000047fadd99cd6f9effadafc346f9023fdafccd6f9023fdafc346f96ffadafccd6f96ffadafccd6f900008afc346f947fadafccd6f947fadafc346f9effadafc
noncomputable def c582tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 922460190968572) c582tlll c582tllr
noncomputable def c582tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6eb7fd6c500006ff7fd6c5346f90011febdcd6f90011febd00006023fd6c58df3500002da9adf3500002da900000effadd9900000023fdd99000d100002da9000060011febd
noncomputable def c582tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x8df350011feddadf350011fedd346f9ff7fd6d5cd6f9ff7fd6d5000d10011feddcd6f9023fd6d5346f9eb7fd6d58df2f00008fcdadf2f00008fcd346f9023fd6d5cd6f9eb7fd6d5
noncomputable def c582tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 889058267085) c582tlrl c582tlrr
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1878711705) c582tll c582tlr
noncomputable def c582trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1a376ffadfe5be6b76ffadfe5be6b700008fe501a3747fadfe5be6b747fadfe58df3547fbfeddadf3547fbfedd8df35ff5bfeddadf35ff5bfedd000d147fbfedd01a3700008fe5
noncomputable def c582trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xd1023fdbb68df35023fdbb6000d10000050a8df3500000522adf3500000522000000004530200000ff5bb302be6b7effadfe501a37023fdfe5be6b7023fdfe50000047fbb302
noncomputable def c582trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28827551719397) c582trll c582trlr
noncomputable def c582trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xd10011fbf68df350011fbf6000060005b7c6346f90005b7d6cd6f90005b7d6000d1ff7fdbb68df35ff7fdbb6000d1eb7fdbb68df35eb7fdbb6adf35eb7fdbb6adf35ff7fdbb6
noncomputable def c582trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1a3700008cffbe6b700008cffbe6b7ff5bfcf701a3747fbfcf7be6b747fbfcf701a370011fcf7be6b70011fcf7000cf000029ef8df2f000029efadf2f000029ef01a37ff5bfcf7
noncomputable def c582trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3060168494545910) c582trrl c582trrr
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3060168531106742) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 901932383965) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x47fbfff5bf0011fff7fdeb7fd023fdeffad6ffad47fad000080000200000), (unpackWindows 12 4 5 0xcd6f9346f9be6b701a37adf358df35000d1adf2f8df2f000cf0000600000), c582t⟩
theorem c582tlll_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tlll.values = true := by
  decide +kernel
theorem c582tllr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tllr.values = true := by
  decide +kernel
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 922460190968572) c582tlll c582tllr (by decide +kernel) c582tlll_closed c582tllr_closed
theorem c582tlrl_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tlrl.values = true := by
  decide +kernel
theorem c582tlrr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tlrr.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 889058267085) c582tlrl c582tlrr (by decide +kernel) c582tlrl_closed c582tlrr_closed
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1878711705) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trll_closed : every (GhostNGram.checkLocal c582M c582S 3) c582trll.values = true := by
  decide +kernel
theorem c582trlr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582trlr.values = true := by
  decide +kernel
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 3) c582trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28827551719397) c582trll c582trlr (by decide +kernel) c582trll_closed c582trlr_closed
theorem c582trrl_closed : every (GhostNGram.checkLocal c582M c582S 3) c582trrl.values = true := by
  decide +kernel
theorem c582trrr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582trrr.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3060168494545910) c582trrl c582trrr (by decide +kernel) c582trrl_closed c582trrr_closed
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3060168531106742) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 3) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 901932383965) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 14125119467
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f403130c7c3100f0c3c0003000f003c3c
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccff33fbcfef0080c203f8c3f
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 21100967467
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f0308c3e03f803130c403c000300003f0c02
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 21740967467
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c313ff3ffc00c4cfcf3f003c000300003f03fc
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3330ffc3f03f8cfe0308c3ef0fbcfe
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 21805015467
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c31ccf303c0cf0031c3033003c00c0000030000c0003c
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0fec308cc2c3f8c023c080cd003700dc3340c2
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 21805023467
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4331ccf0031c0c403cc0f33000003000c30033c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f33080fec3f8f02030b0cd3cc40cd300b0c2
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21805031467
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc7331c0c733c00c4c31c0f30c000f33000003000030033c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0fec308cc2c3fb3023c08c0203370cd0c080c2
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 21805103467
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff400fd00fc40ff10c3f40ffc000c4003c00000c00000ff03031
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcf03f0fff8303f3c3fc00fe0c3f800c20fff4300203f0833fe
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 24748967467
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c43c31030f000310c0c4cf0030f00cc0000000c00003c00003c
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0c0fc3c3f0fcfc00fe033f83f020c0083c020030803c3
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 25388967467
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff0003130ff0f0fcfc3f00ffc0c3f00f3c303f00fc000000c000000f330fc
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f833fe003f8f03efc0f8c0fe0ff080cc20cf083002cc0c40f310030b303e
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc00ff0c0fc3ff3cffcf303fccfcc03f30cfccf0330fffb3ffefc0cc0ff3
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fff3fffccfff3cffc0fff0fffcc3ff0cffcf0ff0c3ff30ff00fff33ff
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcfcc3300), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 25452967467
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f833fe03f0830020030800fe0c0c40ffc000c4003c00000c00000ff00ff1
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff00ffc33ff03ffc00ff0c3fc303f00fcc0ff33c0fcf0ff
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 51367467
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfe0cf0b303e003080f310c0080cc2000c40f3c303f003c000000c000000f03031
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 7734599467
noncomputable def c594tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c03f003cc0f033ccc030c000030000c033c0
noncomputable def c594tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343f1cfc4ff1c0c4c310ff33fc00c4f31
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c594tll c594tlr
noncomputable def c594trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc230f8cc20f0b3c23c080c20f373cd300b0c2
noncomputable def c594trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0ffb3fe03fb0fe33f8ffe
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c594t⟩
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tll.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tlr.values = true := by
  decide +kernel
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594trl.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594trr.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 14134599467
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03100ff000310c0c4003c00000c000f0000303c
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc00fe0c3f800c200f3430023c0080fc2
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 20534599467
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf00fc00f303c0cf30c00f03300000300003033c0
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc73313cc43f1c0c4c310ff33fc00c4331
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0b0c233083c23008f02c3343cdcf340c2
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffe00fc33f33f83fe3cf80fec3fb3fe
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 118639467
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33c000f303c03030c00003000cc003c0
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc4331ccc4f3100c7031c3f03fccff0c31
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf080c2c308cc2cf34c0203370cd0f34f02
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3fe3ff8303c3f8cfe30f8f3e03f83fe
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 182639467
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4c3103c40fc000300000f03fc
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303f8cfe3ff83c20f34c020308c3e
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 246639467
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c4c310fc40fc000300000f03fc
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfe3ff8c3e30080c20f080fe
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 438639467
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fcc0f033cccf30c0cf00c000003000cc0003c
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d03373f13fc400d30c4f31cff0031c0c43f1
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8f3e0f0b3c23f080c2c308c020f373cd3c08cc2
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c303cff8ffec3f8cfe0ff8003
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 502639467
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc0cf333c03f33c000f33000003000c30303c
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc334ff1003700d3cc43f100c703130c73f1
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf83c2cf08fc2030b0c2cf34c023c08cc2
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c303cff8ffec3f8cfe0ff8003
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 566639467
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fcc0f033cccf30c0cf003000003000cc0003c
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40cd33c43f1cfc4f3103c7031cff003130c70f1
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2c308cc20f08c023c080020f373cdc0080c2
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03cff8ffe0c0f0fe33f8f3ec0f8c3e03f83fe
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 630639467
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3100fc4303100ff000310f0c4c3c0000f0cc0000000c00033c000c3c
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c0f03033f83cfe0000c0fc2003f83f020c0083c020030830fe
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 758639467
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc430310f0c403fc000f00c3c000c4c3c033c003f003300000003000030000f00033c0
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc0033030cc0cfe003f830fe0f3f800c20f0083f0200f34000d030340f0d0c0080fc2
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 822639467
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4c3133c43f103f03fc000300000f0031
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccfe0ff8ffe0f08c3e0f34c0203080fe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 1078639467
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f033c00f303cccf30c03303300000300003033c0
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730d0fc73f13fc4331ccc7031cff003130c4f31
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08c3e33083c2cf08f02030b3cdc3343cd300b0c2
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf33c0ccc330ccf3fe3ff8cfe03fb0fe0ff8033
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 1142639467
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3033c00003000cc0003c
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc70f133c43f130c4f31cff0031c0c40f1
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0b0c233083c23008f02c3343cdcf340c2
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccffe0ccf33333f83fe3cf80fec3fb3fe
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1206639467
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3033c00003000cc0003c
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343f1cfc4ff1c0c4c310ff33fc00c4f31
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c23c080c20f373cd300b0c2
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccffe0ccf33333f83fe3cf80fec3fb3fe
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1270639467
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd0c008303100fc403cd00ff00ffc00000c000000f00031
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f30f3f833fe03f0800fe0c3f83ffe
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 14134679467
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f100ff4f031000c43031fc0c4f03cfc0f3c00000000c000000f003fc
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff0fe0c3f8f0fe0c3fc00c203f0830023cff7f3fdfc00800fe
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 118719467
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c4c310fc40fc000300000f03fc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfe3ff8c3e30080c20f080fe
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 182719467
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c4c310fc40fc000300000f03fc
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfe3ff8c3e30080c20f080fe
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 246719467
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c4c310fc40fc000300000f03fc
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f83fe3ff8c3e30080c20f080fe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 438719467
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf00fc00f303c0cf0f00c3003000003000cc033c0
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fdcfc4ff100f4c313cc40310ff33fcc0c43f1
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8f3e0f0b3c23f080c2c308c020ff73fd3c08cc2
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3cff8ffec3f8cfe0ff80c3
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 502719467
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc0cf333c03f33c000f33000003000c30303c
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf40fdcfc4ff10cf73313cc4c3100c70310cc43f1
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8f3e0f0b3c23f080c2c308c020ff73fd3c08cc2
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c3cff8ffec3f8cfe0ff80c3
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 566719467
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f033c00f303cccf30c00f03300000300003033c0
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc4cf103c70f10fc4331ccc7031cff003130c4f31
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f08cc2030b0c20f08302cc0b3fdc3f43fd3008f02
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3cff8ffe0f0f0fe33f8f3e0cfb33e03f83fe
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 630719467
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff43f3100fc4303103ff000310f0c40c3c33f00003c33c00000030000cc0030f0003fc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30300c0f030fff83cfe0cff800030c3f80fc2003f83f020c0083c02003080cfe
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 886719467
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c4c310fc40fc000300000f03fc
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff8c3e30080c20f080fe
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1078719467
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f033c00f303cccf03c0cf033000003000c300fc0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733d0fc73f13fc4331ccc7031cff003130c4f31
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08c3e33083c2cf08f02030b3fdc3f43fd300b0c2
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3c3cccf30fcf3fe3ff8cfe03fb0fe0ff80f3
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1142719467
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c4c310fc40fc000300000f03fc
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff8c3e30080c20f080fe
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1206719467
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c4c310fc40fc000300000f03fc
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff8c3e30080c20f080fe
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1270719467
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c4c310fc40fc000300000f03fc
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff8c3e30080c20f080fe
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 7804967467
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c40c31033f00c3c003f0003133300c30030300cc0000000c00000c00003c
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333c0cfe0ccf800fe00f0c00c20c0f83c020ccc430020cc083c3e
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 9084967467
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333130c433100c40fcc3f30310cf003cc0f33000003000c30333c
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcf0f0fe0f0cfc33cf8cc230f80c23008f02c3080fe
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 21884967467
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fccfe0f08c3e03f8ffe
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 188975467
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0203080fe00c4c31000300000f00cd
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 188983467
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c0cd30080c200c4c31000300000f000d
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 188991467
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c300f8c0203080fe0334c31003403c000300000c4002
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 189015467
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c31ccf303c0cf0031c3033003c00c0000030000c0003c
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3f8cc203f83c30308c023c080cd003700dc3370c2
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 189023467
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc7031ccf003130c403cc0f33000003000c30033c
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc303fb0fe0f0c0c2c308c0203370cd3c08cc2
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 189031467
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc7331c0c733c00c4c31c0f30c000f33000003000030033c
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3f8cc203f83c3030b3023c08c0203370cd0c0b0c2
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 189119467
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0203080fe00c4c31000300000f00fd
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 252967467
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330080c203f8031000300000f0c31
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 7996967467
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c4ccc0000f00c3c00c00c30000000c00033000c0c0
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c00fe033f803c30f00833020f0c433310c00800c2
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 9276967467
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc7031ccf003130c403cc0f33000003000c30033c
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0f0f3c33f0ccc203f80c23008f02c30b0fe
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 14396967467
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0200c4c31f0c7c3c33f003c000300030f3cfc
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f83c3f0f80fe33f80ff
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 22076967467
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fccfe0f08c3e03f8ffe
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 444967467
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4003c030f0003103c00cf0000000c00033000c3c0
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30030800fe033f83c020f0c43f310c0083f02
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1788967467
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f860002bc4be18000af1197c0053bac33f0bd4eeb197c2f53bac000c0009e500034d7479400000000400cf4000010065d00000400cfc0053bac
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x67800040ac32e000102b0cbcd7a9e100000114c080002e85302019e000a6870cb80029a1be1935eaf100000002281000135d0a04067cd7a9e1
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2166355372996) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f862f535debe18bd4d778067ea6bc527e18014d77af8600535de7e2f35ea33af8bcd7a8ce000cbd4d6f9f8b80028cebe2e000a3380678a6bc52
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcfc2f5165f65f0bd4597d97c6a6bd3333f0014597d97c005165f33f029af4cd97c0a6bd33c32fa9af1a80000a6ba1b0001a9ae86ccfc6a6bd33
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3353172425834) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805647806) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9af535d17a98053d4d629ac0010000), (unpackWindows 8 3 5 0x65f067e30cb80cfbe18fc300030000), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2166355372996) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3353172425834) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805647806) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 4348967467
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x300535be0000ba14c08067800040a019fccf27a406780029a1019e2cf27a4000004530200000008a04cfd0053bac33f59e4eeb0003000279400000000400cf40000100000d35d1e500004d74281
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33f4014597ccfd679165f33f401678cc0000a6ba1b0001c9ae86ccfd6799e33019e29af549fab8b3c8ce7eafccf2339fa6733ccc67e98000b319fa60b3ccc67eae000a338067f26bd52
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 913913278) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ccf059e679900b335d33c98053e4d629ac0010000), (unpackWindows 4 3 5 0x33f4033c0030000), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 913913278) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 5628967467
noncomputable def c641tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x8501000015356140517220002918419170d59564d2245c3565593445c89535e4610000654d5911419170009564d2245c0000020000000000008006448000002000001800024452245c00255934
noncomputable def c641tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x8917002a188e8645c35e8623a0064400002029c89100001c2a1917002a188e9c89154d595710000000851809c8910000957145c38000a85a5170e54d7a16900645535655c4000035614602
noncomputable def c641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1722281923873) c641tll c641tlr
noncomputable def c641trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x70e680000282c00000953561b00645654d7169c89109535c7a72245654d71e917190000935645c6553564d58000635654d460001800953519172200254d4645c88d5953518019109535c5a
noncomputable def c641trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x19171654d5a2e245c5953568b89170d593399c645c0953568b89170254d5a2c645c0024ce67891700093399dc39a09535e5b45c380002693d170e54d59a4f70e69654d796c645c3564ce67
noncomputable def c641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1498633755) c641trl c641trr
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 602928413434426) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1535e54d58d59500255654d09534000a000080000), (unpackWindows 8 3 6 0x45c8a245c19171c89100645170e000180000), c641t⟩
theorem c641tll_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tll.values = true := by
  decide +kernel
theorem c641tlr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tlr.values = true := by
  decide +kernel
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1722281923873) c641tll c641tlr (by decide +kernel) c641tll_closed c641tlr_closed
theorem c641trl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641trl.values = true := by
  decide +kernel
theorem c641trr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641trr.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1498633755) c641trl c641trr (by decide +kernel) c641trl_closed c641trr_closed
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 602928413434426) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 9468967467
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19ec8b27840000045302000135d0a0406780029a1019e28b2784cfc0053bac33f1164eeb0003000279400000000400cf40000100000d35d1e500000002281
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33f0014597ccfc459165f019ec9af1480000a6ba1b0000c9ae86df8b8a2c8ce7e2ec8b233800345935be019e000102800300535be7e2e000a3380678a6bc52
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48780034) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135d22c980538b2201459160a2c64d629ac0010000), (unpackWindows 4 3 5 0x33f0033c0030000), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48780034) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 10748967467
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19fc8f27440000045302019e000a6840000002281000135d8a040678a3c9d133e801478c0cfd0053cac33f51e4f2b0003000279400000000400cf40000100000d35d9e50cfa4791e30
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33f4014599ccfd4791667000029aec6c0678a2ca6a019fc8b29a8000726bb1b019e29af569fac8a3c8ce7eb3c8f233800347935be019e000102800300535be7eb2000a338067f26bd5a
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49042178) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c8f051e4d768f26014e3c88051e4d629ac0010000), (unpackWindows 4 3 5 0x33f4033c0030000), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49042178) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 14588967467
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bd8053bac33f0014eeb1f8d8053bacc6f6014eeb0003000279400000000400cf400001006dd000004000034d74794
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e85302c36e000a6876db80029a100000114c080004d74281c6da000af137b68002bc400000008a0406780029a1
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2166408358852) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31b680535dedeee000a3380678a6bc527e1a014d779f8b80028cec36e000102b6db800040a000c014d6fb1bb80028ce
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bd80516df33f00145b7df8d80516dfc6f60145b7f1bd8a6bdb7000029ae86ccfc0a6bdb77e3629af6df7bd8a6bdb7
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3828561032670) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070730) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4d7400a629ac0010000), (unpackWindows 12 3 5 0xdef78dedf8d99f8db6f86dc067ef6dc6dafc340030000), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2166408358852) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3828561032670) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070730) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 17148967467
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc00fe00f0c33c2003080cc2cc0f80f31000c4303103cf0000030000003c303f03002
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 22268967467
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00800c20cfc4303103cc43ff133ff0c0fc30ff0003c00000c00003cf00031
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc0fc3cfff803c3303ff30feccffb303e0cf083fc2003f80ffe
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 23548967467
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc00fe00f0c33c2003080cc2cc0f80f31000c4303103cf0000030000003c303f03002
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part068
