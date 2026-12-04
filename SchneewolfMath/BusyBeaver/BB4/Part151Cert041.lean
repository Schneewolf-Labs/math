import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c4373M : Machine 4 := unpackMachine4 21775980677
noncomputable def c4373tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x76bca0400000032810000f5bca04b1c8000ddc2c7203b77533bc80eddd4cef20003770b1cb5ebdd42c72b7af7533bcadebdd4000ad7ae2f00000000180000a0001230002adeb8bc000a03b62f33bcb5ebdd4
noncomputable def c4373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xde76d7adf94058b5eb7e58e76d7adf9639dadeb7e5de7676d7324058adeb7e5de76b7adf940589db5cc98e76f5d732779dbd75cc9000a76bd71400035eb795000003b5e54002bd6f5c50162f5d732639d9db5cc9
noncomputable def c4373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48150421) c4373tll c4373tlr
noncomputable def c4373trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16276be4ba39dbd6f92ede76f5be4bb79d800038201520000e0a39d80003820162f5be4ba39d8017cf1cef276bd7b40588017cf1cef2f5bd7b639d80ed7e5de7603b5f94b1cbd6f5ed2c7276bd7b779d8017cf1
noncomputable def c4373trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33bc80076efcee403b6afcb1c80076efcee4d7aeaff3b92debabf2c64d7aeafcb1900edabf000a001da9cb1e0000b9fcef80002e7e39d8007e36de7676be4b80588007e36de76001f8d8b192debabf
noncomputable def c4373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447491397934) c4373trl c4373trr
noncomputable def c4373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757510629) c4373tl c4373tr
noncomputable def c4373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76bdeb780ed6bd6b7ac0038000), (unpackWindows 7 3 5 0x1bcee39de7792c7202c40028000), c4373t⟩
theorem c4373tll_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tll.values = true := by
  decide +kernel
theorem c4373tlr_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tlr.values = true := by
  decide +kernel
theorem c4373tl_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48150421) c4373tll c4373tlr (by decide +kernel) c4373tll_closed c4373tlr_closed
theorem c4373trl_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373trl.values = true := by
  decide +kernel
theorem c4373trr_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373trr.values = true := by
  decide +kernel
theorem c4373tr_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447491397934) c4373trl c4373trr (by decide +kernel) c4373trl_closed c4373trr_closed
theorem c4373t_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757510629) c4373tl c4373tr (by decide +kernel) c4373tl_closed c4373tr_closed
noncomputable def c4373 : VerifiedNonhalting4 := ⟨c4373M,
  GhostNGram.check_neverHalts c4373M c4373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4373t_closed)⟩
noncomputable def c4374M : Machine 4 := unpackMachine4 21807980677
noncomputable def c4374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd03ff4f0fd00ff433fd0fff000f1000c0303c0cff00ff1
noncomputable def c4374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc30fffc3fff3ff3cff8fffe3fff4f0323c3fbf03f
noncomputable def c4374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c4374tl c4374tr
noncomputable def c4374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4374t⟩
theorem c4374tl_closed : every (GhostNGram.checkLocal c4374M c4374S 2) c4374tl.values = true := by
  decide +kernel
theorem c4374tr_closed : every (GhostNGram.checkLocal c4374M c4374S 2) c4374tr.values = true := by
  decide +kernel
theorem c4374t_closed : every (GhostNGram.checkLocal c4374M c4374S 2) c4374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c4374tl c4374tr (by decide +kernel) c4374tl_closed c4374tr_closed
noncomputable def c4374 : VerifiedNonhalting4 := ⟨c4374M,
  GhostNGram.check_neverHalts c4374M c4374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4374t_closed)⟩
noncomputable def c4375M : Machine 4 := unpackMachine4 21891188677
noncomputable def c4375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f20f0c0fd00c0c3c03c43fd
noncomputable def c4375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4375t⟩
theorem c4375t_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375t.values = true := by
  decide +kernel
noncomputable def c4375 : VerifiedNonhalting4 := ⟨c4375M,
  GhostNGram.check_neverHalts c4375M c4375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4375t_closed)⟩
noncomputable def c4376M : Machine 4 := unpackMachine4 22147188677
noncomputable def c4376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbcf20fc83c3f0c80f10ff4c3c00c03303cf3f32
noncomputable def c4376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4376t⟩
theorem c4376t_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376t.values = true := by
  decide +kernel
noncomputable def c4376 : VerifiedNonhalting4 := ⟨c4376M,
  GhostNGram.check_neverHalts c4376M c4376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4376t_closed)⟩
noncomputable def c4377M : Machine 4 := unpackMachine4 22211188677
noncomputable def c4377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c333fc3fdf0c83f230f033100c0cf03fc00f1
noncomputable def c4377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4377t⟩
theorem c4377t_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377t.values = true := by
  decide +kernel
noncomputable def c4377 : VerifiedNonhalting4 := ⟨c4377M,
  GhostNGram.check_neverHalts c4377M c4377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4377t_closed)⟩
noncomputable def c4378M : Machine 4 := unpackMachine4 22275188677
noncomputable def c4378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccffffcbcf20fc80c30cc83fdf0c8f3c00c0c3c03c7f32
noncomputable def c4378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4378t⟩
theorem c4378t_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378t.values = true := by
  decide +kernel
noncomputable def c4378 : VerifiedNonhalting4 := ⟨c4378M,
  GhostNGram.check_neverHalts c4378M c4378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4378t_closed)⟩
noncomputable def c4379M : Machine 4 := unpackMachine4 22339188677
noncomputable def c4379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000c3f2ffc8303fcc83fdf0c8f3c00c0c3c03c7cf2
noncomputable def c4379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4379t⟩
theorem c4379t_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379t.values = true := by
  decide +kernel
noncomputable def c4379 : VerifiedNonhalting4 := ⟨c4379M,
  GhostNGram.check_neverHalts c4379M c4379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4379t_closed)⟩
noncomputable def c4380M : Machine 4 := unpackMachine4 22659188677
noncomputable def c4380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333fc3fd00c0c3c03c7c32
noncomputable def c4380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4380t⟩
theorem c4380t_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380t.values = true := by
  decide +kernel
noncomputable def c4380 : VerifiedNonhalting4 := ⟨c4380M,
  GhostNGram.check_neverHalts c4380M c4380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4380t_closed)⟩
noncomputable def c4381M : Machine 4 := unpackMachine4 22915188677
noncomputable def c4381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fcc3fd00c0c3c03c7c32
noncomputable def c4381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4381t⟩
theorem c4381t_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381t.values = true := by
  decide +kernel
noncomputable def c4381 : VerifiedNonhalting4 := ⟨c4381M,
  GhostNGram.check_neverHalts c4381M c4381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4381t_closed)⟩
noncomputable def c4382M : Machine 4 := unpackMachine4 22979188677
noncomputable def c4382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fcc3fd00c0c3c03c7c32
noncomputable def c4382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4382t⟩
theorem c4382t_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382t.values = true := by
  decide +kernel
noncomputable def c4382 : VerifiedNonhalting4 := ⟨c4382M,
  GhostNGram.check_neverHalts c4382M c4382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4382t_closed)⟩
noncomputable def c4383M : Machine 4 := unpackMachine4 21891196677
noncomputable def c4383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc320f0c0fd00c0c3c03c43fd
noncomputable def c4383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4383t⟩
theorem c4383t_closed : every (GhostNGram.checkLocal c4383M c4383S 1) c4383t.values = true := by
  decide +kernel
noncomputable def c4383 : VerifiedNonhalting4 := ⟨c4383M,
  GhostNGram.check_neverHalts c4383M c4383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4383t_closed)⟩
noncomputable def c4384M : Machine 4 := unpackMachine4 22147196677
noncomputable def c4384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf20f0c0f10ff4c3c00c03303cf3c32
noncomputable def c4384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4384t⟩
theorem c4384t_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384t.values = true := by
  decide +kernel
noncomputable def c4384 : VerifiedNonhalting4 := ⟨c4384M,
  GhostNGram.check_neverHalts c4384M c4384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4384t_closed)⟩
noncomputable def c4385M : Machine 4 := unpackMachine4 22211196677
noncomputable def c4385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fdf0c83c330f033100c0cf03fc00f1
noncomputable def c4385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4385t⟩
theorem c4385t_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385t.values = true := by
  decide +kernel
noncomputable def c4385 : VerifiedNonhalting4 := ⟨c4385M,
  GhostNGram.check_neverHalts c4385M c4385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4385t_closed)⟩
noncomputable def c4386M : Machine 4 := unpackMachine4 22275196677
noncomputable def c4386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff030fcf2ffc83c30cc83fdf0c8f3c00c0c3c03c7f32
noncomputable def c4386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4386t⟩
theorem c4386t_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386t.values = true := by
  decide +kernel
noncomputable def c4386 : VerifiedNonhalting4 := ⟨c4386M,
  GhostNGram.check_neverHalts c4386M c4386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4386t_closed)⟩
noncomputable def c4387M : Machine 4 := unpackMachine4 22339196677
noncomputable def c4387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0fff2000c3c3fcc83fdf0c8f3c00c0c3c03c7cf2
noncomputable def c4387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4387t⟩
theorem c4387t_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387t.values = true := by
  decide +kernel
noncomputable def c4387 : VerifiedNonhalting4 := ⟨c4387M,
  GhostNGram.check_neverHalts c4387M c4387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4387t_closed)⟩
noncomputable def c4388M : Machine 4 := unpackMachine4 22659196677
noncomputable def c4388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fd00c0c3c03c7c32
noncomputable def c4388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4388t⟩
theorem c4388t_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388t.values = true := by
  decide +kernel
noncomputable def c4388 : VerifiedNonhalting4 := ⟨c4388M,
  GhostNGram.check_neverHalts c4388M c4388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4388t_closed)⟩
noncomputable def c4389M : Machine 4 := unpackMachine4 22915196677
noncomputable def c4389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fcc3fd00c0c3c03c7c32
noncomputable def c4389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4389t⟩
theorem c4389t_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389t.values = true := by
  decide +kernel
noncomputable def c4389 : VerifiedNonhalting4 := ⟨c4389M,
  GhostNGram.check_neverHalts c4389M c4389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4389t_closed)⟩
noncomputable def c4390M : Machine 4 := unpackMachine4 22979196677
noncomputable def c4390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83f303c403030f03fd
noncomputable def c4390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4390t⟩
theorem c4390t_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390t.values = true := by
  decide +kernel
noncomputable def c4390 : VerifiedNonhalting4 := ⟨c4390M,
  GhostNGram.check_neverHalts c4390M c4390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4390t_closed)⟩
noncomputable def c4391M : Machine 4 := unpackMachine4 23046244677
noncomputable def c4391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7c3c00c303030f00fc
noncomputable def c4391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33ff3cef0c8c0e0f38fce
noncomputable def c4391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4391tl c4391tr
noncomputable def c4391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4391t⟩
theorem c4391tl_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tl.values = true := by
  decide +kernel
theorem c4391tr_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tr.values = true := by
  decide +kernel
theorem c4391t_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4391tl c4391tr (by decide +kernel) c4391tl_closed c4391tr_closed
noncomputable def c4391 : VerifiedNonhalting4 := ⟨c4391M,
  GhostNGram.check_neverHalts c4391M c4391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4391t_closed)⟩
noncomputable def c4392M : Machine 4 := unpackMachine4 23049460677
noncomputable def c4392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0cdf0c83ce00c40f100c0c3030f000d
noncomputable def c4392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4392t⟩
theorem c4392t_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392t.values = true := by
  decide +kernel
noncomputable def c4392 : VerifiedNonhalting4 := ⟨c4392M,
  GhostNGram.check_neverHalts c4392M c4392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4392t_closed)⟩
noncomputable def c4393M : Machine 4 := unpackMachine4 23049468677
noncomputable def c4393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3200383ce00c40f100c0c3030f00cd
noncomputable def c4393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4393t⟩
theorem c4393t_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393t.values = true := by
  decide +kernel
noncomputable def c4393 : VerifiedNonhalting4 := ⟨c4393M,
  GhostNGram.check_neverHalts c4393M c4393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4393t_closed)⟩
noncomputable def c4394M : Machine 4 := unpackMachine4 23049492677
noncomputable def c4394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c83ce0f340f10334c3c00c03303cf3c32
noncomputable def c4394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4394t⟩
theorem c4394t_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394t.values = true := by
  decide +kernel
noncomputable def c4394 : VerifiedNonhalting4 := ⟨c4394M,
  GhostNGram.check_neverHalts c4394M c4394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4394t_closed)⟩
noncomputable def c4395M : Machine 4 := unpackMachine4 23049500677
noncomputable def c4395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33fc0cd0f37c3230f033100c0cf03fc00f1
noncomputable def c4395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4395t⟩
theorem c4395t_closed : every (GhostNGram.checkLocal c4395M c4395S 1) c4395t.values = true := by
  decide +kernel
noncomputable def c4395 : VerifiedNonhalting4 := ⟨c4395M,
  GhostNGram.check_neverHalts c4395M c4395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4395t_closed)⟩
noncomputable def c4396M : Machine 4 := unpackMachine4 23049532677
noncomputable def c4396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83ce03c403030f00fd
noncomputable def c4396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4396t⟩
theorem c4396t_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396t.values = true := by
  decide +kernel
noncomputable def c4396 : VerifiedNonhalting4 := ⟨c4396M,
  GhostNGram.check_neverHalts c4396M c4396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4396t_closed)⟩
noncomputable def c4397M : Machine 4 := unpackMachine4 23049540677
noncomputable def c4397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c3c3030f00f1
noncomputable def c4397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce33f7cfdf0cb3ce
noncomputable def c4397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4397tl c4397tr
noncomputable def c4397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4397t⟩
theorem c4397tl_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tl.values = true := by
  decide +kernel
theorem c4397tr_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tr.values = true := by
  decide +kernel
theorem c4397t_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4397tl c4397tr (by decide +kernel) c4397tl_closed c4397tr_closed
noncomputable def c4397 : VerifiedNonhalting4 := ⟨c4397M,
  GhostNGram.check_neverHalts c4397M c4397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4397t_closed)⟩
noncomputable def c4398M : Machine 4 := unpackMachine4 23049548677
noncomputable def c4398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce33fcc0ec3f7c320f380f1c3c4c3c00c0c30c0c40fd
noncomputable def c4398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4398t⟩
theorem c4398t_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398t.values = true := by
  decide +kernel
noncomputable def c4398 : VerifiedNonhalting4 := ⟨c4398M,
  GhostNGram.check_neverHalts c4398M c4398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4398t_closed)⟩
noncomputable def c4399M : Machine 4 := unpackMachine4 23049572677
noncomputable def c4399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c4399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ffcf3f03fccff3ffc
noncomputable def c4399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4399tll c4399tlr
noncomputable def c4399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fd3fc7ff1c0f70fd
noncomputable def c4399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3cef038ccef33b3ce
noncomputable def c4399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4399trl c4399trr
noncomputable def c4399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4399tl c4399tr
noncomputable def c4399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4399t⟩
theorem c4399tll_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tll.values = true := by
  decide +kernel
theorem c4399tlr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tlr.values = true := by
  decide +kernel
theorem c4399tl_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4399tll c4399tlr (by decide +kernel) c4399tll_closed c4399tlr_closed
theorem c4399trl_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399trl.values = true := by
  decide +kernel
theorem c4399trr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399trr.values = true := by
  decide +kernel
theorem c4399tr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4399trl c4399trr (by decide +kernel) c4399trl_closed c4399trr_closed
theorem c4399t_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4399tl c4399tr (by decide +kernel) c4399tl_closed c4399tr_closed
noncomputable def c4399 : VerifiedNonhalting4 := ⟨c4399M,
  GhostNGram.check_neverHalts c4399M c4399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4399t_closed)⟩
noncomputable def c4400M : Machine 4 := unpackMachine4 23049580677
noncomputable def c4400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f133f3cfc00c0c3030f3031
noncomputable def c4400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfceff38cfff0383ce03f70fdf0cb3ce
noncomputable def c4400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4400tl c4400tr
noncomputable def c4400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4400t⟩
theorem c4400tl_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tl.values = true := by
  decide +kernel
theorem c4400tr_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tr.values = true := by
  decide +kernel
theorem c4400t_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4400tl c4400tr (by decide +kernel) c4400tl_closed c4400tr_closed
noncomputable def c4400 : VerifiedNonhalting4 := ⟨c4400M,
  GhostNGram.check_neverHalts c4400M c4400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4400t_closed)⟩
noncomputable def c4401M : Machine 4 := unpackMachine4 23436644677
noncomputable def c4401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc320ccbf323cf00f100c033030f0032
noncomputable def c4401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0c30f0ccff0c380ce0fcbff200383ce
noncomputable def c4401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4401tl c4401tr
noncomputable def c4401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4401t⟩
theorem c4401tl_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tl.values = true := by
  decide +kernel
theorem c4401tr_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tr.values = true := by
  decide +kernel
theorem c4401t_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4401tl c4401tr (by decide +kernel) c4401tl_closed c4401tr_closed
noncomputable def c4401 : VerifiedNonhalting4 := ⟨c4401M,
  GhostNGram.check_neverHalts c4401M c4401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4401t_closed)⟩
noncomputable def c4402M : Machine 4 := unpackMachine4 23439844677
noncomputable def c4402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c3ffc83ce03ffcf2f0cbf323cf00300cc0c3c03c43f2
noncomputable def c4402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4402t⟩
theorem c4402t_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402t.values = true := by
  decide +kernel
noncomputable def c4402 : VerifiedNonhalting4 := ⟨c4402M,
  GhostNGram.check_neverHalts c4402M c4402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4402t_closed)⟩
noncomputable def c4403M : Machine 4 := unpackMachine4 23759844677
noncomputable def c4403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ce00f380ff200fc8f3f23ffc800f13c0c833fc000c0303c0fff0f0f2
noncomputable def c4403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfff0fffc33ff00fffc3ff03ffc00fff03fc0ff303f38ffcef00fc30ff
noncomputable def c4403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c4403tl c4403tr
noncomputable def c4403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4403t⟩
theorem c4403tl_closed : every (GhostNGram.checkLocal c4403M c4403S 2) c4403tl.values = true := by
  decide +kernel
theorem c4403tr_closed : every (GhostNGram.checkLocal c4403M c4403S 2) c4403tr.values = true := by
  decide +kernel
theorem c4403t_closed : every (GhostNGram.checkLocal c4403M c4403S 2) c4403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c4403tl c4403tr (by decide +kernel) c4403tl_closed c4403tr_closed
noncomputable def c4403 : VerifiedNonhalting4 := ⟨c4403M,
  GhostNGram.check_neverHalts c4403M c4403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4403t_closed)⟩
noncomputable def c4404M : Machine 4 := unpackMachine4 24079844677
noncomputable def c4404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc8f0ce3cfc8f0f200fc80ff203fc43ffc003c4303c000c00ff00cff0f032
noncomputable def c4404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3ffc3fff0cffc03fff0ffc0ffff03ffc03f003fcffce3cf380fce03fcc30ff
noncomputable def c4404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c4404tl c4404tr
noncomputable def c4404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4404t⟩
theorem c4404tl_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404tl.values = true := by
  decide +kernel
theorem c4404tr_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404tr.values = true := by
  decide +kernel
theorem c4404t_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c4404tl c4404tr (by decide +kernel) c4404tl_closed c4404tr_closed
noncomputable def c4404 : VerifiedNonhalting4 := ⟨c4404M,
  GhostNGram.check_neverHalts c4404M c4404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4404t_closed)⟩
noncomputable def c4405M : Machine 4 := unpackMachine4 24143844677
noncomputable def c4405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233c83f1f0cbcf233c4ffc03c7c3c00c0c3c33f3cf1
noncomputable def c4405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0ff0330fccfcef3383ceff380ff
noncomputable def c4405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4405tl c4405tr
noncomputable def c4405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4405t⟩
theorem c4405tl_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tl.values = true := by
  decide +kernel
theorem c4405tr_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tr.values = true := by
  decide +kernel
theorem c4405t_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4405tl c4405tr (by decide +kernel) c4405tl_closed c4405tr_closed
noncomputable def c4405 : VerifiedNonhalting4 := ⟨c4405M,
  GhostNGram.check_neverHalts c4405M c4405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4405t_closed)⟩
noncomputable def c4406M : Machine 4 := unpackMachine4 23062244677
noncomputable def c4406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20f380f1f0c8c3c00c03303cf3f32
noncomputable def c4406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4406t⟩
theorem c4406t_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406t.values = true := by
  decide +kernel
noncomputable def c4406 : VerifiedNonhalting4 := ⟨c4406M,
  GhostNGram.check_neverHalts c4406M c4406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4406t_closed)⟩
noncomputable def c4407M : Machine 4 := unpackMachine4 23065452677
noncomputable def c4407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f33f03fc0c3cc3c0cf000c303003c03f0
noncomputable def c4407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc40f133c4ffc33f3cfc0ff3ffc
noncomputable def c4407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c4407tll c4407tlr
noncomputable def c4407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0c34f0dfc34c0d3fc7ff10037c0d
noncomputable def c4407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33ffcce303bc0e33383ce
noncomputable def c4407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4407trl c4407trr
noncomputable def c4407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4407tl c4407tr
noncomputable def c4407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4407t⟩
theorem c4407tll_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tll.values = true := by
  decide +kernel
theorem c4407tlr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tlr.values = true := by
  decide +kernel
theorem c4407tl_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c4407tll c4407tlr (by decide +kernel) c4407tll_closed c4407tlr_closed
theorem c4407trl_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407trl.values = true := by
  decide +kernel
theorem c4407trr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407trr.values = true := by
  decide +kernel
theorem c4407tr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4407trl c4407trr (by decide +kernel) c4407trl_closed c4407trr_closed
theorem c4407t_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4407tl c4407tr (by decide +kernel) c4407tl_closed c4407tr_closed
noncomputable def c4407 : VerifiedNonhalting4 := ⟨c4407M,
  GhostNGram.check_neverHalts c4407M c4407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4407t_closed)⟩
noncomputable def c4408M : Machine 4 := unpackMachine4 23065460677
noncomputable def c4408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38cff0f3400d0337c320cc4c3c00c4cf000c0c303fc00f1
noncomputable def c4408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4408t⟩
theorem c4408t_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408t.values = true := by
  decide +kernel
noncomputable def c4408 : VerifiedNonhalting4 := ⟨c4408M,
  GhostNGram.check_neverHalts c4408M c4408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4408t_closed)⟩
noncomputable def c4409M : Machine 4 := unpackMachine4 23065468677
noncomputable def c4409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33fc3cdf0c80ce30f033100c0cf03fc00f1
noncomputable def c4409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4409t⟩
theorem c4409t_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409t.values = true := by
  decide +kernel
noncomputable def c4409 : VerifiedNonhalting4 := ⟨c4409M,
  GhostNGram.check_neverHalts c4409M c4409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4409t_closed)⟩
noncomputable def c4410M : Machine 4 := unpackMachine4 23065492677
noncomputable def c4410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3ce33ffcf2f0cbf32ffc80f13cf03313fc00300cc0cf030f03cd
noncomputable def c4410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4410t⟩
theorem c4410t_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410t.values = true := by
  decide +kernel
noncomputable def c4410 : VerifiedNonhalting4 := ⟨c4410M,
  GhostNGram.check_neverHalts c4410M c4410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4410t_closed)⟩
noncomputable def c4411M : Machine 4 := unpackMachine4 23065500677
noncomputable def c4411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3cdf0c83ce30f033100c0cf03fc00f1
noncomputable def c4411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4411t⟩
theorem c4411t_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411t.values = true := by
  decide +kernel
noncomputable def c4411 : VerifiedNonhalting4 := ⟨c4411M,
  GhostNGram.check_neverHalts c4411M c4411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4411t_closed)⟩
noncomputable def c4412M : Machine 4 := unpackMachine4 23065532677
noncomputable def c4412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f40f130f7ffcf3f0ffc0cc7c3cffc0c3cf3c0030f0c0cf03fc0cfc
noncomputable def c4412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff38cff0f3bc0ef338fcefff43fd3ff4cfd3cf7f3df3f7c32
noncomputable def c4412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4412tl c4412tr
noncomputable def c4412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4412t⟩
theorem c4412tl_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tl.values = true := by
  decide +kernel
theorem c4412tr_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tr.values = true := by
  decide +kernel
theorem c4412t_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4412tl c4412tr (by decide +kernel) c4412tl_closed c4412tr_closed
noncomputable def c4412 : VerifiedNonhalting4 := ⟨c4412M,
  GhostNGram.check_neverHalts c4412M c4412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4412t_closed)⟩
noncomputable def c4413M : Machine 4 := unpackMachine4 23065540677
noncomputable def c4413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f4ff1ffc4cf10cc40f1f3c7ffcf0f3cfc3fc0030f0c0cf030f3c31
noncomputable def c4413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffce33fc3cef03bcce3f3bffd0ff4ffd33f433d3cf7f3df3f7c32
noncomputable def c4413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4413tl c4413tr
noncomputable def c4413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4413t⟩
theorem c4413tl_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tl.values = true := by
  decide +kernel
theorem c4413tr_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tr.values = true := by
  decide +kernel
theorem c4413t_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4413tl c4413tr (by decide +kernel) c4413tl_closed c4413tr_closed
noncomputable def c4413 : VerifiedNonhalting4 := ⟨c4413M,
  GhostNGram.check_neverHalts c4413M c4413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4413t_closed)⟩
noncomputable def c4414M : Machine 4 := unpackMachine4 23065556677
noncomputable def c4414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fdf0c83ce30f033100c0cf03fc00f1
noncomputable def c4414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4414t⟩
theorem c4414t_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414t.values = true := by
  decide +kernel
noncomputable def c4414 : VerifiedNonhalting4 := ⟨c4414M,
  GhostNGram.check_neverHalts c4414M c4414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4414t_closed)⟩
noncomputable def c4415M : Machine 4 := unpackMachine4 23065572677
noncomputable def c4415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0fc403d0cc4cfc3ff00f13cf0ff030f0cf000c00f00fc00fc
noncomputable def c4415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bf0ef33bfcef03bff2303bf320ff7c32f3c8f0e
noncomputable def c4415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4415tl c4415tr
noncomputable def c4415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4415t⟩
theorem c4415tl_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415tl.values = true := by
  decide +kernel
theorem c4415tr_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415tr.values = true := by
  decide +kernel
theorem c4415t_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4415tl c4415tr (by decide +kernel) c4415tl_closed c4415tr_closed
noncomputable def c4415 : VerifiedNonhalting4 := ⟨c4415M,
  GhostNGram.check_neverHalts c4415M c4415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4415t_closed)⟩
noncomputable def c4416M : Machine 4 := unpackMachine4 23065580677
noncomputable def c4416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d0cc40f10fc4f3c33f0ff000c0cf030f0ffc
noncomputable def c4416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3383ceff3bff2f03bf320ff7c32f3cbf0e
noncomputable def c4416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4416tl c4416tr
noncomputable def c4416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4416t⟩
theorem c4416tl_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tl.values = true := by
  decide +kernel
theorem c4416tr_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tr.values = true := by
  decide +kernel
theorem c4416t_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4416tl c4416tr (by decide +kernel) c4416tl_closed c4416tr_closed
noncomputable def c4416 : VerifiedNonhalting4 := ⟨c4416M,
  GhostNGram.check_neverHalts c4416M c4416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4416t_closed)⟩
noncomputable def c4417M : Machine 4 := unpackMachine4 23452644677
noncomputable def c4417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bcf2ffc80c30cc80f1f0c8c3c00c03303cf3f32
noncomputable def c4417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4417t⟩
theorem c4417t_closed : every (GhostNGram.checkLocal c4417M c4417S 1) c4417t.values = true := by
  decide +kernel
noncomputable def c4417 : VerifiedNonhalting4 := ⟨c4417M,
  GhostNGram.check_neverHalts c4417M c4417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4417t_closed)⟩
noncomputable def c4418M : Machine 4 := unpackMachine4 24092644677
noncomputable def c4418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf320fc4032f0c8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f3bfce03ccf0efc38c0effc800ef03bcce
noncomputable def c4418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4418tl c4418tr
noncomputable def c4418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4418t⟩
theorem c4418tl_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tl.values = true := by
  decide +kernel
theorem c4418tr_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tr.values = true := by
  decide +kernel
theorem c4418t_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4418tl c4418tr (by decide +kernel) c4418tl_closed c4418tr_closed
noncomputable def c4418 : VerifiedNonhalting4 := ⟨c4418M,
  GhostNGram.check_neverHalts c4418M c4418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4418t_closed)⟩
noncomputable def c4419M : Machine 4 := unpackMachine4 24156644677
noncomputable def c4419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf200cbc320cc8ffc03c4f3c00c0c3c33f03f1
noncomputable def c4419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3ceff380f33c3bf0e0038c0ef03bcce
noncomputable def c4419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4419tl c4419tr
noncomputable def c4419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4419t⟩
theorem c4419tl_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419tl.values = true := by
  decide +kernel
theorem c4419tr_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419tr.values = true := by
  decide +kernel
theorem c4419t_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4419tl c4419tr (by decide +kernel) c4419tl_closed c4419tr_closed
noncomputable def c4419 : VerifiedNonhalting4 := ⟨c4419M,
  GhostNGram.check_neverHalts c4419M c4419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4419t_closed)⟩
noncomputable def c4420M : Machine 4 := unpackMachine4 23199844677
noncomputable def c4420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffc83f1f0cbf3233f0ffc00c0c3c3cf00f1
noncomputable def c4420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0f3bfcefc380cef338303
noncomputable def c4420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4420tl c4420tr
noncomputable def c4420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4420t⟩
theorem c4420tl_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tl.values = true := by
  decide +kernel
theorem c4420tr_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tr.values = true := by
  decide +kernel
theorem c4420t_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4420tl c4420tr (by decide +kernel) c4420tl_closed c4420tr_closed
noncomputable def c4420 : VerifiedNonhalting4 := ⟨c4420M,
  GhostNGram.check_neverHalts c4420M c4420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4420t_closed)⟩
noncomputable def c4421M : Machine 4 := unpackMachine4 23455844677
noncomputable def c4421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffc83ce0c0fc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4421t⟩
theorem c4421t_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421t.values = true := by
  decide +kernel
noncomputable def c4421 : VerifiedNonhalting4 := ⟨c4421M,
  GhostNGram.check_neverHalts c4421M c4421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4421t_closed)⟩
noncomputable def c4422M : Machine 4 := unpackMachine4 24095844677
noncomputable def c4422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33330fcf3ff3383cef03bf0e033bfce
noncomputable def c4422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4422tl c4422tr
noncomputable def c4422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4422t⟩
theorem c4422tl_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tl.values = true := by
  decide +kernel
theorem c4422tr_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tr.values = true := by
  decide +kernel
theorem c4422t_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4422tl c4422tr (by decide +kernel) c4422tl_closed c4422tr_closed
noncomputable def c4422 : VerifiedNonhalting4 := ⟨c4422M,
  GhostNGram.check_neverHalts c4422M c4422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4422t_closed)⟩
noncomputable def c4423M : Machine 4 := unpackMachine4 24159844677
noncomputable def c4423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffc83ce0ccfc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4423t⟩
theorem c4423t_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423t.values = true := by
  decide +kernel
noncomputable def c4423 : VerifiedNonhalting4 := ⟨c4423M,
  GhostNGram.check_neverHalts c4423M c4423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4423t_closed)⟩
noncomputable def c4424M : Machine 4 := unpackMachine4 23078252677
noncomputable def c4424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0f0fcfc3f033fc0c0f3f03c000c3f030f00f030fc
noncomputable def c4424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032fc33730323c0c800f10fff0fffcffff0f0cd
noncomputable def c4424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c4424tll c4424tlr
noncomputable def c4424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff833fe3cffbf3fe3c3fbf0fefcfc8f03efc0f803fe
noncomputable def c4424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffc3fc3fff3fffc30ff3fffbfffef03fcf0ff
noncomputable def c4424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c4424trl c4424trr
noncomputable def c4424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c4424tl c4424tr
noncomputable def c4424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c4424t⟩
theorem c4424tll_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424tll.values = true := by
  decide +kernel
theorem c4424tlr_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424tlr.values = true := by
  decide +kernel
theorem c4424tl_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c4424tll c4424tlr (by decide +kernel) c4424tll_closed c4424tlr_closed
theorem c4424trl_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424trl.values = true := by
  decide +kernel
theorem c4424trr_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424trr.values = true := by
  decide +kernel
theorem c4424tr_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c4424trl c4424trr (by decide +kernel) c4424trl_closed c4424trr_closed
theorem c4424t_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c4424tl c4424tr (by decide +kernel) c4424tl_closed c4424tr_closed
noncomputable def c4424 : VerifiedNonhalting4 := ⟨c4424M,
  GhostNGram.check_neverHalts c4424M c4424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4424t_closed)⟩
noncomputable def c4425M : Machine 4 := unpackMachine4 23078260677
noncomputable def c4425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f130f0cfc00c0c30f0c3cfc
noncomputable def c4425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffef0cbc3ec334ccdf3343fe
noncomputable def c4425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4425tl c4425tr
noncomputable def c4425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4425t⟩
theorem c4425tl_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tl.values = true := by
  decide +kernel
theorem c4425tr_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tr.values = true := by
  decide +kernel
theorem c4425t_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4425tl c4425tr (by decide +kernel) c4425tl_closed c4425tr_closed
noncomputable def c4425 : VerifiedNonhalting4 := ⟨c4425M,
  GhostNGram.check_neverHalts c4425M c4425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4425t_closed)⟩
noncomputable def c4426M : Machine 4 := unpackMachine4 23078268677
noncomputable def c4426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33340f1c3c40cd30f0cfc00c0c30f0c3cfc
noncomputable def c4426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0f83fef0c803ec0fb3fe
noncomputable def c4426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4426tl c4426tr
noncomputable def c4426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4426t⟩
theorem c4426tl_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tl.values = true := by
  decide +kernel
theorem c4426tr_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tr.values = true := by
  decide +kernel
theorem c4426t_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4426tl c4426tr (by decide +kernel) c4426tl_closed c4426tr_closed
noncomputable def c4426 : VerifiedNonhalting4 := ⟨c4426M,
  GhostNGram.check_neverHalts c4426M c4426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4426t_closed)⟩
noncomputable def c4427M : Machine 4 := unpackMachine4 23078276677
noncomputable def c4427tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f3f0fc0cff3f03c000c3f0300c0f030fc
noncomputable def c4427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f8f0f2fc3c8f032003c4f0cdfc337f032
noncomputable def c4427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c4427tll c4427tlr
noncomputable def c4427trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffbf3fe03ff833fe3c3fbf0fe00ff8f3fe
noncomputable def c4427trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ffffffbc03f0c3fff0ff
noncomputable def c4427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c4427trl c4427trr
noncomputable def c4427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c4427tl c4427tr
noncomputable def c4427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4427t⟩
theorem c4427tll_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427tll.values = true := by
  decide +kernel
theorem c4427tlr_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427tlr.values = true := by
  decide +kernel
theorem c4427tl_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c4427tll c4427tlr (by decide +kernel) c4427tll_closed c4427tlr_closed
theorem c4427trl_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427trl.values = true := by
  decide +kernel
theorem c4427trr_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427trr.values = true := by
  decide +kernel
theorem c4427tr_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c4427trl c4427trr (by decide +kernel) c4427trl_closed c4427trr_closed
theorem c4427t_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c4427tl c4427tr (by decide +kernel) c4427tl_closed c4427tr_closed
noncomputable def c4427 : VerifiedNonhalting4 := ⟨c4427M,
  GhostNGram.check_neverHalts c4427M c4427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4427t_closed)⟩
noncomputable def c4428M : Machine 4 := unpackMachine4 23078292677
noncomputable def c4428tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fc3ccf3f33c0c3f3f03c000c3f0300c0f0333c
noncomputable def c4428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f2fc334f032fc0c800f10cff0f3fcfcff0f0cd
noncomputable def c4428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c4428tll c4428tlr
noncomputable def c4428trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffe0cff8f3fefcffbf0fe3c0fbf03e3c3f803fe
noncomputable def c4428trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff3fffbfffe0c3fff0ff
noncomputable def c4428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c4428trl c4428trr
noncomputable def c4428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c4428tl c4428tr
noncomputable def c4428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4428t⟩
theorem c4428tll_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428tll.values = true := by
  decide +kernel
theorem c4428tlr_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428tlr.values = true := by
  decide +kernel
theorem c4428tl_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c4428tll c4428tlr (by decide +kernel) c4428tll_closed c4428tlr_closed
theorem c4428trl_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428trl.values = true := by
  decide +kernel
theorem c4428trr_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428trr.values = true := by
  decide +kernel
theorem c4428tr_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c4428trl c4428trr (by decide +kernel) c4428trl_closed c4428trr_closed
theorem c4428t_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c4428tl c4428tr (by decide +kernel) c4428tl_closed c4428tr_closed
noncomputable def c4428 : VerifiedNonhalting4 := ⟨c4428M,
  GhostNGram.check_neverHalts c4428M c4428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4428t_closed)⟩
noncomputable def c4429M : Machine 4 := unpackMachine4 23078300677
noncomputable def c4429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c4429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df03433103c400d3ff3ffcfcf0cfcf3f0031
noncomputable def c4429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c4429tll c4429tlr
noncomputable def c4429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8fcdff37c323337ccd3c37f0d03343cd
noncomputable def c4429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ff8ffef0fbf3ef3fbffe
noncomputable def c4429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4429trl c4429trr
noncomputable def c4429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c4429tl c4429tr
noncomputable def c4429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4429t⟩
theorem c4429tll_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tll.values = true := by
  decide +kernel
theorem c4429tlr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tlr.values = true := by
  decide +kernel
theorem c4429tl_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c4429tll c4429tlr (by decide +kernel) c4429tll_closed c4429tlr_closed
theorem c4429trl_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429trl.values = true := by
  decide +kernel
theorem c4429trr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429trr.values = true := by
  decide +kernel
theorem c4429tr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4429trl c4429trr (by decide +kernel) c4429trl_closed c4429trr_closed
theorem c4429t_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c4429tl c4429tr (by decide +kernel) c4429tl_closed c4429tr_closed
noncomputable def c4429 : VerifiedNonhalting4 := ⟨c4429M,
  GhostNGram.check_neverHalts c4429M c4429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4429t_closed)⟩
noncomputable def c4430M : Machine 4 := unpackMachine4 23078316677
noncomputable def c4430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fc0cff3f33c0c3f0f0fcfc0f0333c000c3f0300c0f0f33c
noncomputable def c4430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8f0f2fc3c8f03efc334f032fcff000f13c337f032
noncomputable def c4430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c4430tll c4430tlr
noncomputable def c4430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe0fff833fe3cffbf3fe3f3fbfcfefc3f80cfe0f3f803fe
noncomputable def c4430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3fffccfc30ffffff8333f3ccfcf0ff
noncomputable def c4430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c4430trl c4430trr
noncomputable def c4430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c4430tl c4430tr
noncomputable def c4430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c4430t⟩
theorem c4430tll_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430tll.values = true := by
  decide +kernel
theorem c4430tlr_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430tlr.values = true := by
  decide +kernel
theorem c4430tl_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c4430tll c4430tlr (by decide +kernel) c4430tll_closed c4430tlr_closed
theorem c4430trl_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430trl.values = true := by
  decide +kernel
theorem c4430trr_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430trr.values = true := by
  decide +kernel
theorem c4430tr_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c4430trl c4430trr (by decide +kernel) c4430trl_closed c4430trr_closed
theorem c4430t_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c4430tl c4430tr (by decide +kernel) c4430tl_closed c4430tr_closed
noncomputable def c4430 : VerifiedNonhalting4 := ⟨c4430M,
  GhostNGram.check_neverHalts c4430M c4430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4430t_closed)⟩
noncomputable def c4431M : Machine 4 := unpackMachine4 23078332677
noncomputable def c4431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0cbc3e3ff8cfdf3f00f1f0f0030f0c0c3c33f3cfd
noncomputable def c4431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4431t⟩
theorem c4431t_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431t.values = true := by
  decide +kernel
noncomputable def c4431 : VerifiedNonhalting4 := ⟨c4431M,
  GhostNGram.check_neverHalts c4431M c4431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4431t_closed)⟩
noncomputable def c4432M : Machine 4 := unpackMachine4 23078340677
noncomputable def c4432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c3030f3cfc
noncomputable def c4432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef3f7c32f0f8ffe
noncomputable def c4432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4432tl c4432tr
noncomputable def c4432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4432t⟩
theorem c4432tl_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432tl.values = true := by
  decide +kernel
theorem c4432tr_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432tr.values = true := by
  decide +kernel
theorem c4432t_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4432tl c4432tr (by decide +kernel) c4432tl_closed c4432tr_closed
noncomputable def c4432 : VerifiedNonhalting4 := ⟨c4432M,
  GhostNGram.check_neverHalts c4432M c4432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4432t_closed)⟩
noncomputable def c4433M : Machine 4 := unpackMachine4 23078348677
noncomputable def c4433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc32f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c4433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4433t⟩
theorem c4433t_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433t.values = true := by
  decide +kernel
noncomputable def c4433 : VerifiedNonhalting4 := ⟨c4433M,
  GhostNGram.check_neverHalts c4433M c4433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4433t_closed)⟩
noncomputable def c4434M : Machine 4 := unpackMachine4 23078356677
noncomputable def c4434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00f133f7c3c00c3c3030f0cfc
noncomputable def c4434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3f33fc3fef0f8cfef3f8ffe
noncomputable def c4434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4434tl c4434tr
noncomputable def c4434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4434t⟩
theorem c4434tl_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434tl.values = true := by
  decide +kernel
theorem c4434tr_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434tr.values = true := by
  decide +kernel
theorem c4434t_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4434tl c4434tr (by decide +kernel) c4434tl_closed c4434tr_closed
noncomputable def c4434 : VerifiedNonhalting4 := ⟨c4434M,
  GhostNGram.check_neverHalts c4434M c4434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4434t_closed)⟩
noncomputable def c4435M : Machine 4 := unpackMachine4 23078372677
noncomputable def c4435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c3030f3cfc
noncomputable def c4435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef3f7c32f0f83fe
noncomputable def c4435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4435tl c4435tr
noncomputable def c4435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4435t⟩
theorem c4435tl_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tl.values = true := by
  decide +kernel
theorem c4435tr_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tr.values = true := by
  decide +kernel
theorem c4435t_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4435tl c4435tr (by decide +kernel) c4435tl_closed c4435tr_closed
noncomputable def c4435 : VerifiedNonhalting4 := ⟨c4435M,
  GhostNGram.check_neverHalts c4435M c4435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4435t_closed)⟩
noncomputable def c4436M : Machine 4 := unpackMachine4 23078380677
noncomputable def c4436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c4436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3e0ff4ffdfff7cfe
noncomputable def c4436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4436tl c4436tr
noncomputable def c4436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4436t⟩
theorem c4436tl_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tl.values = true := by
  decide +kernel
theorem c4436tr_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tr.values = true := by
  decide +kernel
theorem c4436t_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4436tl c4436tr (by decide +kernel) c4436tl_closed c4436tr_closed
noncomputable def c4436 : VerifiedNonhalting4 := ⟨c4436M,
  GhostNGram.check_neverHalts c4436M c4436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4436t_closed)⟩
noncomputable def c4437M : Machine 4 := unpackMachine4 23078388677
noncomputable def c4437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc32f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c4437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4437t⟩
theorem c4437t_closed : every (GhostNGram.checkLocal c4437M c4437S 1) c4437t.values = true := by
  decide +kernel
noncomputable def c4437 : VerifiedNonhalting4 := ⟨c4437M,
  GhostNGram.check_neverHalts c4437M c4437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4437t_closed)⟩
noncomputable def c4438M : Machine 4 := unpackMachine4 23078396677
noncomputable def c4438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0f8f032fc0c8f0fdfcff000f1fc3f433fc3c3f3f0fcfc0f00030fc0c0303c0c3f0f3fc
noncomputable def c4438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffcf0ffffff830fffc3fc3ffefcff80ffe0cff8f0fefc3f803fe3cff8fffe
noncomputable def c4438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c4438tl c4438tr
noncomputable def c4438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4438t⟩
theorem c4438tl_closed : every (GhostNGram.checkLocal c4438M c4438S 2) c4438tl.values = true := by
  decide +kernel
theorem c4438tr_closed : every (GhostNGram.checkLocal c4438M c4438S 2) c4438tr.values = true := by
  decide +kernel
theorem c4438t_closed : every (GhostNGram.checkLocal c4438M c4438S 2) c4438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c4438tl c4438tr (by decide +kernel) c4438tl_closed c4438tr_closed
noncomputable def c4438 : VerifiedNonhalting4 := ⟨c4438M,
  GhostNGram.check_neverHalts c4438M c4438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4438t_closed)⟩
noncomputable def c4439M : Machine 4 := unpackMachine4 23081460677
noncomputable def c4439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffb3fe33340cdc337c3200340f1c3c4c3c00c0c3000c700d
noncomputable def c4439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4439t⟩
theorem c4439t_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439t.values = true := by
  decide +kernel
noncomputable def c4439 : VerifiedNonhalting4 := ⟨c4439M,
  GhostNGram.check_neverHalts c4439M c4439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4439t_closed)⟩
noncomputable def c4440M : Machine 4 := unpackMachine4 23081468677
noncomputable def c4440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8cfff0cb03e0ff80f1c3c4c3c00c3c3030c4ccd
noncomputable def c4440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4440t⟩
theorem c4440t_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440t.values = true := by
  decide +kernel
noncomputable def c4440 : VerifiedNonhalting4 := ⟨c4440M,
  GhostNGram.check_neverHalts c4440M c4440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4440t_closed)⟩
noncomputable def c4441M : Machine 4 := unpackMachine4 23081500677
noncomputable def c4441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c34f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffff20ff8cfff0cbf3233343cd3f37cf2
noncomputable def c4441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4441tl c4441tr
noncomputable def c4441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4441t⟩
theorem c4441tl_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tl.values = true := by
  decide +kernel
theorem c4441tr_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tr.values = true := by
  decide +kernel
theorem c4441t_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4441tl c4441tr (by decide +kernel) c4441tl_closed c4441tr_closed
noncomputable def c4441 : VerifiedNonhalting4 := ⟨c4441M,
  GhostNGram.check_neverHalts c4441M c4441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4441t_closed)⟩
noncomputable def c4442M : Machine 4 := unpackMachine4 23081508677
noncomputable def c4442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c3cf0f0cf1
noncomputable def c4442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fe0cf8f3efcf8ffe
noncomputable def c4442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4442tl c4442tr
noncomputable def c4442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4442t⟩
theorem c4442tl_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442tl.values = true := by
  decide +kernel
theorem c4442tr_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442tr.values = true := by
  decide +kernel
theorem c4442t_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4442tl c4442tr (by decide +kernel) c4442tl_closed c4442tr_closed
noncomputable def c4442 : VerifiedNonhalting4 := ⟨c4442M,
  GhostNGram.check_neverHalts c4442M c4442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4442t_closed)⟩
noncomputable def c4443M : Machine 4 := unpackMachine4 23081532677
noncomputable def c4443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefff8cfdf3f7c3c00c0c3c03c7c32
noncomputable def c4443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4443t⟩
theorem c4443t_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443t.values = true := by
  decide +kernel
noncomputable def c4443 : VerifiedNonhalting4 := ⟨c4443M,
  GhostNGram.check_neverHalts c4443M c4443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4443t_closed)⟩
noncomputable def c4444M : Machine 4 := unpackMachine4 23081540677
noncomputable def c4444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc320ffbffe33f40f1f0f4c3c00c3c30f0c7cfd
noncomputable def c4444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4444t⟩
theorem c4444t_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444t.values = true := by
  decide +kernel
noncomputable def c4444 : VerifiedNonhalting4 := ⟨c4444M,
  GhostNGram.check_neverHalts c4444M c4444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4444t_closed)⟩
noncomputable def c4445M : Machine 4 := unpackMachine4 23081548677
noncomputable def c4445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc3e0ffbffef3f40f133f4c3c00c3c30f0c7c32
noncomputable def c4445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4445t⟩
theorem c4445t_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445t.values = true := by
  decide +kernel
noncomputable def c4445 : VerifiedNonhalting4 := ⟨c4445M,
  GhostNGram.check_neverHalts c4445M c4445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4445t_closed)⟩
noncomputable def c4446M : Machine 4 := unpackMachine4 23081572677
noncomputable def c4446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f4ffcfff3c3133f3cfc00c3c3030f03fc
noncomputable def c4446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef3f7c32f0f83fe
noncomputable def c4446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4446tl c4446tr
noncomputable def c4446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4446t⟩
theorem c4446tl_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tl.values = true := by
  decide +kernel
theorem c4446tr_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tr.values = true := by
  decide +kernel
theorem c4446t_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4446tl c4446tr (by decide +kernel) c4446tl_closed c4446tr_closed
noncomputable def c4446 : VerifiedNonhalting4 := ⟨c4446M,
  GhostNGram.check_neverHalts c4446M c4446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4446t_closed)⟩
noncomputable def c4447M : Machine 4 := unpackMachine4 23081580677
noncomputable def c4447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c4447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0fbcfe3ff7ffdf0c83fe
noncomputable def c4447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4447tl c4447tr
noncomputable def c4447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4447t⟩
theorem c4447tl_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tl.values = true := by
  decide +kernel
theorem c4447tr_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tr.values = true := by
  decide +kernel
theorem c4447t_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4447tl c4447tr (by decide +kernel) c4447tl_closed c4447tr_closed
noncomputable def c4447 : VerifiedNonhalting4 := ⟨c4447M,
  GhostNGram.check_neverHalts c4447M c4447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4447t_closed)⟩
noncomputable def c4448M : Machine 4 := unpackMachine4 23081588677
noncomputable def c4448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83fe03c403030f0cfd
noncomputable def c4448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4448t⟩
theorem c4448t_closed : every (GhostNGram.checkLocal c4448M c4448S 1) c4448t.values = true := by
  decide +kernel
noncomputable def c4448 : VerifiedNonhalting4 := ⟨c4448M,
  GhostNGram.check_neverHalts c4448M c4448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4448t_closed)⟩
noncomputable def c4449M : Machine 4 := unpackMachine4 23084644677
noncomputable def c4449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33f80f100c0c3cf0cbcfe
noncomputable def c4449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4449t⟩
theorem c4449t_closed : every (GhostNGram.checkLocal c4449M c4449S 1) c4449t.values = true := by
  decide +kernel
noncomputable def c4449 : VerifiedNonhalting4 := ⟨c4449M,
  GhostNGram.check_neverHalts c4449M c4449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4449t_closed)⟩
noncomputable def c4450M : Machine 4 := unpackMachine4 23087844677
noncomputable def c4450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xff8cff03c403030f3c32
noncomputable def c4450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4450t⟩
theorem c4450t_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450t.values = true := by
  decide +kernel
noncomputable def c4450 : VerifiedNonhalting4 := ⟨c4450M,
  GhostNGram.check_neverHalts c4450M c4450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4450t_closed)⟩
noncomputable def c4451M : Machine 4 := unpackMachine4 23094244677
noncomputable def c4451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33ffcfef0cbc3e0ff8ffc03c4c3c00c03f033f03f1
noncomputable def c4451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4451t⟩
theorem c4451t_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451t.values = true := by
  decide +kernel
noncomputable def c4451 : VerifiedNonhalting4 := ⟨c4451M,
  GhostNGram.check_neverHalts c4451M c4451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4451t_closed)⟩
noncomputable def c4452M : Machine 4 := unpackMachine4 23097460677
noncomputable def c4452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc037ff100373f1c3c43f13fc40313ff3ffc33f003030c0c3cf3f00f1
noncomputable def c4452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33ff3fef3f83fe3ffbc323f37fcd0f370cd3337ccdcf37c3e
noncomputable def c4452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4452tl c4452tr
noncomputable def c4452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4452t⟩
theorem c4452tl_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452tl.values = true := by
  decide +kernel
theorem c4452tr_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452tr.values = true := by
  decide +kernel
theorem c4452t_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4452tl c4452tr (by decide +kernel) c4452tl_closed c4452tr_closed
noncomputable def c4452 : VerifiedNonhalting4 := ⟨c4452M,
  GhostNGram.check_neverHalts c4452M c4452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4452t_closed)⟩
noncomputable def c4453M : Machine 4 := unpackMachine4 23097468677
noncomputable def c4453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdffc4ccd0fc4cf1f3c4ff1fff3cfc3ff3c3c00c0c3c33f00f1
noncomputable def c4453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff83fecffbffec3fbc3e03fbc323f37fcdc0fbcfe
noncomputable def c4453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4453tl c4453tr
noncomputable def c4453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4453t⟩
theorem c4453tl_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453tl.values = true := by
  decide +kernel
theorem c4453tr_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453tr.values = true := by
  decide +kernel
theorem c4453t_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4453tl c4453tr (by decide +kernel) c4453tl_closed c4453tr_closed
noncomputable def c4453 : VerifiedNonhalting4 := ⟨c4453M,
  GhostNGram.check_neverHalts c4453M c4453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4453t_closed)⟩
noncomputable def c4454M : Machine 4 := unpackMachine4 23097500677
noncomputable def c4454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc430d0cc4ffc00c40f13cf0ff030f0f3000c0c3033c0cfc
noncomputable def c4454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ffbf3ef3fbffeffcbf32f3c8fcd33343cdf0cbc3e
noncomputable def c4454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4454tl c4454tr
noncomputable def c4454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4454t⟩
theorem c4454tl_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454tl.values = true := by
  decide +kernel
theorem c4454tr_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454tr.values = true := by
  decide +kernel
theorem c4454t_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4454tl c4454tr (by decide +kernel) c4454tl_closed c4454tr_closed
noncomputable def c4454 : VerifiedNonhalting4 := ⟨c4454M,
  GhostNGram.check_neverHalts c4454M c4454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4454t_closed)⟩
noncomputable def c4455M : Machine 4 := unpackMachine4 23097508677
noncomputable def c4455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83f13334fcd33f0ffc00c0c3c3cf00f1
noncomputable def c4455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fefff8cff0cfbf3ef3cbff2f0fbcfe
noncomputable def c4455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4455tl c4455tr
noncomputable def c4455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4455t⟩
theorem c4455tl_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455tl.values = true := by
  decide +kernel
theorem c4455tr_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455tr.values = true := by
  decide +kernel
theorem c4455t_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4455tl c4455tr (by decide +kernel) c4455tl_closed c4455tr_closed
noncomputable def c4455 : VerifiedNonhalting4 := ⟨c4455M,
  GhostNGram.check_neverHalts c4455M c4455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4455t_closed)⟩
noncomputable def c4456M : Machine 4 := unpackMachine4 23097532677
noncomputable def c4456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c43f133f3cfc00c0c3cf0f0ffc
noncomputable def c4456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0fbcfe3ff7ffdf0c83fe
noncomputable def c4456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4456tl c4456tr
noncomputable def c4456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4456t⟩
theorem c4456tl_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tl.values = true := by
  decide +kernel
theorem c4456tr_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tr.values = true := by
  decide +kernel
theorem c4456t_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4456tl c4456tr (by decide +kernel) c4456tl_closed c4456tr_closed
noncomputable def c4456 : VerifiedNonhalting4 := ⟨c4456M,
  GhostNGram.check_neverHalts c4456M c4456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4456t_closed)⟩
noncomputable def c4457M : Machine 4 := unpackMachine4 23097540677
noncomputable def c4457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c4457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0fbcfe3ff7ffdf0c83fe
noncomputable def c4457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4457tl c4457tr
noncomputable def c4457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4457t⟩
theorem c4457tl_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457tl.values = true := by
  decide +kernel
theorem c4457tr_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457tr.values = true := by
  decide +kernel
theorem c4457t_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4457tl c4457tr (by decide +kernel) c4457tl_closed c4457tr_closed
noncomputable def c4457 : VerifiedNonhalting4 := ⟨c4457M,
  GhostNGram.check_neverHalts c4457M c4457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4457t_closed)⟩
noncomputable def c4458M : Machine 4 := unpackMachine4 23097548677
noncomputable def c4458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8cfff3fbc32f0f83fe33f40f10fc4cfc00c0c3c3ff0ffd
noncomputable def c4458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4458t⟩
theorem c4458t_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458t.values = true := by
  decide +kernel
noncomputable def c4458 : VerifiedNonhalting4 := ⟨c4458M,
  GhostNGram.check_neverHalts c4458M c4458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4458t_closed)⟩
noncomputable def c4459M : Machine 4 := unpackMachine4 23097556677
noncomputable def c4459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfd0ff4ffd3ff00f100c0c3c33f03f1
noncomputable def c4459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbffe33fbcfe0ffbc3f
noncomputable def c4459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4459tl c4459tr
noncomputable def c4459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4459t⟩
theorem c4459tl_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tl.values = true := by
  decide +kernel
theorem c4459tr_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tr.values = true := by
  decide +kernel
theorem c4459t_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4459tl c4459tr (by decide +kernel) c4459tl_closed c4459tr_closed
noncomputable def c4459 : VerifiedNonhalting4 := ⟨c4459M,
  GhostNGram.check_neverHalts c4459M c4459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4459t_closed)⟩
noncomputable def c4460M : Machine 4 := unpackMachine4 23097572677
noncomputable def c4460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4cfc00c03f030f03fc
noncomputable def c4460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff8ffefff8cfe3ff7c32f0fbcfe
noncomputable def c4460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4460tl c4460tr
noncomputable def c4460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4460t⟩
theorem c4460tl_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460tl.values = true := by
  decide +kernel
theorem c4460tr_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460tr.values = true := by
  decide +kernel
theorem c4460t_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4460tl c4460tr (by decide +kernel) c4460tl_closed c4460tr_closed
noncomputable def c4460 : VerifiedNonhalting4 := ⟨c4460M,
  GhostNGram.check_neverHalts c4460M c4460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4460t_closed)⟩
noncomputable def c4461M : Machine 4 := unpackMachine4 23097580677
noncomputable def c4461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbffef0f8ffdf0cbcfe33f40f10fc4cfc00c0c3c3ff03fd
noncomputable def c4461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4461t⟩
theorem c4461t_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461t.values = true := by
  decide +kernel
noncomputable def c4461 : VerifiedNonhalting4 := ⟨c4461M,
  GhostNGram.check_neverHalts c4461M c4461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4461t_closed)⟩
noncomputable def c4462M : Machine 4 := unpackMachine4 23097588677
noncomputable def c4462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8cfff3fbc32f0f83fe33f40f10fc4cfc00c0c3c3ff0ffd
noncomputable def c4462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4462t⟩
theorem c4462t_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462t.values = true := by
  decide +kernel
noncomputable def c4462 : VerifiedNonhalting4 := ⟨c4462M,
  GhostNGram.check_neverHalts c4462M c4462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4462t_closed)⟩
noncomputable def c4463M : Machine 4 := unpackMachine4 23484644677
noncomputable def c4463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff83f2ffc83c3fcc80f1f0c8c3c00c03303cf3cf2
noncomputable def c4463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4463t⟩
theorem c4463t_closed : every (GhostNGram.checkLocal c4463M c4463S 1) c4463t.values = true := by
  decide +kernel
noncomputable def c4463 : VerifiedNonhalting4 := ⟨c4463M,
  GhostNGram.check_neverHalts c4463M c4463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4463t_closed)⟩
noncomputable def c4464M : Machine 4 := unpackMachine4 24124644677
noncomputable def c4464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4cfc00c03f030f0ffc
noncomputable def c4464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c4464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4464tl c4464tr
noncomputable def c4464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4464t⟩
theorem c4464tl_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464tl.values = true := by
  decide +kernel
theorem c4464tr_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464tr.values = true := by
  decide +kernel
theorem c4464t_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4464tl c4464tr (by decide +kernel) c4464tl_closed c4464tr_closed
noncomputable def c4464 : VerifiedNonhalting4 := ⟨c4464M,
  GhostNGram.check_neverHalts c4464M c4464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4464t_closed)⟩
noncomputable def c4465M : Machine 4 := unpackMachine4 24188644677
noncomputable def c4465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffe0fcc3fe33fbcfe3ff83f20fc7c323ff003030f0cfc03c7c3e
noncomputable def c4465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4465t⟩
theorem c4465t_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465t.values = true := by
  decide +kernel
noncomputable def c4465 : VerifiedNonhalting4 := ⟨c4465M,
  GhostNGram.check_neverHalts c4465M c4465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4465t_closed)⟩
noncomputable def c4466M : Machine 4 := unpackMachine4 23487844677
noncomputable def c4466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fef3cbff20f0c0f1f0c8c3c00c03303cf3f32
noncomputable def c4466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4466t⟩
theorem c4466t_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466t.values = true := by
  decide +kernel
noncomputable def c4466 : VerifiedNonhalting4 := ⟨c4466M,
  GhostNGram.check_neverHalts c4466M c4466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4466t_closed)⟩
noncomputable def c4467M : Machine 4 := unpackMachine4 24127844677
noncomputable def c4467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ffbc3ef3fbffe0fc4ffc03c4c3c00c03f033f3c32
noncomputable def c4467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4467t⟩
theorem c4467t_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467t.values = true := by
  decide +kernel
noncomputable def c4467 : VerifiedNonhalting4 := ⟨c4467M,
  GhostNGram.check_neverHalts c4467M c4467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4467t_closed)⟩
noncomputable def c4468M : Machine 4 := unpackMachine4 24191844677
noncomputable def c4468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f3f0c80f10fc4cfc00c0c3c3ff3c3e
noncomputable def c4468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4468t⟩
theorem c4468t_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468t.values = true := by
  decide +kernel
noncomputable def c4468 : VerifiedNonhalting4 := ⟨c4468M,
  GhostNGram.check_neverHalts c4468M c4468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4468t_closed)⟩
noncomputable def c4469M : Machine 4 := unpackMachine4 24451060677
noncomputable def c4469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3ff0f37c320f0c0f10034c3c00c0c3000c40cd
noncomputable def c4469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4469t⟩
theorem c4469t_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469t.values = true := by
  decide +kernel
noncomputable def c4469 : VerifiedNonhalting4 := ⟨c4469M,
  GhostNGram.check_neverHalts c4469M c4469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4469t_closed)⟩
noncomputable def c4470M : Machine 4 := unpackMachine4 24451076677
noncomputable def c4470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0ff33fc3c3000c0c300fc3cd00340cd00c403030c0c3c03c7c32
noncomputable def c4470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4470t⟩
theorem c4470t_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470t.values = true := by
  decide +kernel
noncomputable def c4470 : VerifiedNonhalting4 := ⟨c4470M,
  GhostNGram.check_neverHalts c4470M c4470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4470t_closed)⟩
noncomputable def c4471M : Machine 4 := unpackMachine4 24451092677
noncomputable def c4471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ffffcbf32f3c83c30f340f10334c3c00c03303cf3c32
noncomputable def c4471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4471t⟩
theorem c4471t_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471t.values = true := by
  decide +kernel
noncomputable def c4471 : VerifiedNonhalting4 := ⟨c4471M,
  GhostNGram.check_neverHalts c4471M c4471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4471t_closed)⟩
noncomputable def c4472M : Machine 4 := unpackMachine4 24451140677
noncomputable def c4472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0c40f100c3c3030f0c3d
noncomputable def c4472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3c33ff7ffdf0c8cff
noncomputable def c4472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4472tl c4472tr
noncomputable def c4472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4472t⟩
theorem c4472tl_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tl.values = true := by
  decide +kernel
theorem c4472tr_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tr.values = true := by
  decide +kernel
theorem c4472t_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4472tl c4472tr (by decide +kernel) c4472tl_closed c4472tr_closed
noncomputable def c4472 : VerifiedNonhalting4 := ⟨c4472M,
  GhostNGram.check_neverHalts c4472M c4472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4472t_closed)⟩
noncomputable def c4473M : Machine 4 := unpackMachine4 24451156677
noncomputable def c4473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fc3fdf0c80f100c0c3c03f43c3
noncomputable def c4473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4473t⟩
theorem c4473t_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473t.values = true := by
  decide +kernel
noncomputable def c4473 : VerifiedNonhalting4 := ⟨c4473M,
  GhostNGram.check_neverHalts c4473M c4473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4473t_closed)⟩
noncomputable def c4474M : Machine 4 := unpackMachine4 24534244677
noncomputable def c4474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f3bff203383c3fcc80f1f0c8c3c00c03303cf3cf2
noncomputable def c4474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4474t⟩
theorem c4474t_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474t.values = true := by
  decide +kernel
noncomputable def c4474 : VerifiedNonhalting4 := ⟨c4474M,
  GhostNGram.check_neverHalts c4474M c4474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4474t_closed)⟩
noncomputable def c4475M : Machine 4 := unpackMachine4 24566244677
noncomputable def c4475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c333fc3fe03fbcfefffbc3203c43f133f00300fc0c3c3ff3c3e
noncomputable def c4475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4475t⟩
theorem c4475t_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475t.values = true := by
  decide +kernel
noncomputable def c4475 : VerifiedNonhalting4 := ⟨c4475M,
  GhostNGram.check_neverHalts c4475M c4475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4475t_closed)⟩
noncomputable def c4476M : Machine 4 := unpackMachine4 24707044677
noncomputable def c4476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c3f3cbff233fc0f1f0c8c3c00c03303cf3f32
noncomputable def c4476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4476t⟩
theorem c4476t_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476t.values = true := by
  decide +kernel
noncomputable def c4476 : VerifiedNonhalting4 := ⟨c4476M,
  GhostNGram.check_neverHalts c4476M c4476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4476t_closed)⟩
noncomputable def c4477M : Machine 4 := unpackMachine4 24771060677
noncomputable def c4477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0ccff0f3400d0337c320cc4c3c00c4cf000c0c303fc00f1
noncomputable def c4477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4477t⟩
theorem c4477t_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477t.values = true := by
  decide +kernel
noncomputable def c4477 : VerifiedNonhalting4 := ⟨c4477M,
  GhostNGram.check_neverHalts c4477M c4477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4477t_closed)⟩
noncomputable def c4478M : Machine 4 := unpackMachine4 24771092677
noncomputable def c4478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c0cc4ff000c033033c0c3c
noncomputable def c4478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffff2f0cbf32f3c83c3
noncomputable def c4478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4478tl c4478tr
noncomputable def c4478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4478t⟩
theorem c4478tl_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tl.values = true := by
  decide +kernel
theorem c4478tr_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tr.values = true := by
  decide +kernel
theorem c4478t_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4478tl c4478tr (by decide +kernel) c4478tl_closed c4478tr_closed
noncomputable def c4478 : VerifiedNonhalting4 := ⟨c4478M,
  GhostNGram.check_neverHalts c4478M c4478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4478t_closed)⟩
noncomputable def c4479M : Machine 4 := unpackMachine4 24771108677
noncomputable def c4479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320cc40f10f34c3c00c0cf03fc0f3c
noncomputable def c4479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0c3fccbcf2ffc83c3
noncomputable def c4479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4479tl c4479tr
noncomputable def c4479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4479t⟩
theorem c4479tl_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tl.values = true := by
  decide +kernel
theorem c4479tr_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tr.values = true := by
  decide +kernel
theorem c4479t_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4479tl c4479tr (by decide +kernel) c4479tl_closed c4479tr_closed
noncomputable def c4479 : VerifiedNonhalting4 := ⟨c4479M,
  GhostNGram.check_neverHalts c4479M c4479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4479t_closed)⟩
noncomputable def c4480M : Machine 4 := unpackMachine4 24771140677
noncomputable def c4480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433103c7c3d3fc0c3c00c3c3033c3c31
noncomputable def c4480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0c83c30ff4ffdfff4cff
noncomputable def c4480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4480tl c4480tr
noncomputable def c4480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4480t⟩
theorem c4480tl_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480tl.values = true := by
  decide +kernel
theorem c4480tr_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480tr.values = true := by
  decide +kernel
theorem c4480t_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4480tl c4480tr (by decide +kernel) c4480tl_closed c4480tr_closed
noncomputable def c4480 : VerifiedNonhalting4 := ⟨c4480M,
  GhostNGram.check_neverHalts c4480M c4480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4480t_closed)⟩
noncomputable def c4481M : Machine 4 := unpackMachine4 24771188677
noncomputable def c4481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3fff0c83f20f0c33103c4ff000c0cf030f03fd
noncomputable def c4481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4481t⟩
theorem c4481t_closed : every (GhostNGram.checkLocal c4481M c4481S 1) c4481t.values = true := by
  decide +kernel
noncomputable def c4481 : VerifiedNonhalting4 := ⟨c4481M,
  GhostNGram.check_neverHalts c4481M c4481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4481t_closed)⟩
noncomputable def c4482M : Machine 4 := unpackMachine4 24835044677
noncomputable def c4482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fff2030ccfffccbc320cc8f3c00c0c3c03c7cf2
noncomputable def c4482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4482t⟩
theorem c4482t_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482t.values = true := by
  decide +kernel
noncomputable def c4482 : VerifiedNonhalting4 := ⟨c4482M,
  GhostNGram.check_neverHalts c4482M c4482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4482t_closed)⟩
noncomputable def c4483M : Machine 4 := unpackMachine4 25039844677
noncomputable def c4483tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0405580003829de603b6fb1379b6adbec9de6dab6fb27798000bc40012dab6f5000480edbbc00000000600002800058c4de60002f1137980edbec
noncomputable def c4483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137c000089f9df0000227c0001daf483000156d520c00000ed797bcee76d70d809bd5b5c36026e001f0daf3b8007c36026e76d70daf3bd5b5c36
noncomputable def c4483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245787317122) c4483tll c4483tlr
noncomputable def c4483trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137980076df9de6001db7e77c00eddd74df0dab775e77c36addd7026edab6b3ef3bb6adacf000a001dabc09b80edacfbcee03b6b3d37c00eddd7
noncomputable def c4483trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9bd5bb9e3bcef56ee78ef3b80119e3026e76ee78ef3b9dbb9e34de756d5b7e779d5b56df4de676d5b7e7799db56df001356d5b7c09b80119e3
noncomputable def c4483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1239111391) c4483trl c4483trr
noncomputable def c4483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57334439) c4483tl c4483tr
noncomputable def c4483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada9db56d5a03b40038000), (unpackWindows 7 3 5 0x179dc09bcef34de600240028000), c4483t⟩
theorem c4483tll_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tll.values = true := by
  decide +kernel
theorem c4483tlr_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tlr.values = true := by
  decide +kernel
theorem c4483tl_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245787317122) c4483tll c4483tlr (by decide +kernel) c4483tll_closed c4483tlr_closed
theorem c4483trl_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483trl.values = true := by
  decide +kernel
theorem c4483trr_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483trr.values = true := by
  decide +kernel
theorem c4483tr_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1239111391) c4483trl c4483trr (by decide +kernel) c4483trl_closed c4483trr_closed
theorem c4483t_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57334439) c4483tl c4483tr (by decide +kernel) c4483tl_closed c4483tr_closed
noncomputable def c4483 : VerifiedNonhalting4 := ⟨c4483M,
  GhostNGram.check_neverHalts c4483M c4483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4483t_closed)⟩
noncomputable def c4484M : Machine 4 := unpackMachine4 25062244677
noncomputable def c4484tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x337cb66dbcc4df203b6f3337c80edbcc4df2d9b6f3337c800089c00000000600002800058c4df2000227000480edbbc
noncomputable def c4484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26f36cf2d809b9db3cb6be6e76cf2d809b8007cb60000000ca040558000382be620000e0af9b8007cb6
noncomputable def c4484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1265032148) c4484tll c4484tlr
noncomputable def c4484trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1276cdb7d37c80076c7cdf2001db1c000366daa7000076bd20c0004db5483000003b5e5c00280076af
noncomputable def c4484trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679ef9b80ed9e7026ed9b679f37ccdb36dfcdf276cdb7c004cdb36df4df336cdb7c09b80ed9e7
noncomputable def c4484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339121415903) c4484trl c4484trr
noncomputable def c4484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638596790) c4484tl c4484tr
noncomputable def c4484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 7 3 5 0x19be537cdf37026e00240028000), c4484t⟩
theorem c4484tll_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tll.values = true := by
  decide +kernel
theorem c4484tlr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tlr.values = true := by
  decide +kernel
theorem c4484tl_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1265032148) c4484tll c4484tlr (by decide +kernel) c4484tll_closed c4484tlr_closed
theorem c4484trl_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484trl.values = true := by
  decide +kernel
theorem c4484trr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484trr.values = true := by
  decide +kernel
theorem c4484tr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339121415903) c4484trl c4484trr (by decide +kernel) c4484trl_closed c4484trr_closed
theorem c4484t_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638596790) c4484tl c4484tr (by decide +kernel) c4484tl_closed c4484tr_closed
noncomputable def c4484 : VerifiedNonhalting4 := ⟨c4484M,
  GhostNGram.check_neverHalts c4484M c4484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4484t_closed)⟩
noncomputable def c4485M : Machine 4 := unpackMachine4 25071844677
noncomputable def c4485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fc0fcf0fe3cff8fffe0fff000f1000c0303c0cff0f032
noncomputable def c4485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c4485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c4485tl c4485tr
noncomputable def c4485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4485t⟩
theorem c4485tl_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485tl.values = true := by
  decide +kernel
theorem c4485tr_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485tr.values = true := by
  decide +kernel
theorem c4485t_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c4485tl c4485tr (by decide +kernel) c4485tl_closed c4485tr_closed
noncomputable def c4485 : VerifiedNonhalting4 := ⟨c4485M,
  GhostNGram.check_neverHalts c4485M c4485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4485t_closed)⟩
noncomputable def c4486M : Machine 4 := unpackMachine4 25091060677
noncomputable def c4486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f370cdc0340cd33340f1c3c4c3c00c0c3000c400d
noncomputable def c4486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfc323f37fcd0fcfff3
noncomputable def c4486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4486tl c4486tr
noncomputable def c4486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4486t⟩
theorem c4486tl_closed : every (GhostNGram.checkLocal c4486M c4486S 1) c4486tl.values = true := by
  decide +kernel
theorem c4486tr_closed : every (GhostNGram.checkLocal c4486M c4486S 1) c4486tr.values = true := by
  decide +kernel
theorem c4486t_closed : every (GhostNGram.checkLocal c4486M c4486S 1) c4486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4486tl c4486tr (by decide +kernel) c4486tl_closed c4486tr_closed
noncomputable def c4486 : VerifiedNonhalting4 := ⟨c4486M,
  GhostNGram.check_neverHalts c4486M c4486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4486t_closed)⟩
noncomputable def c4487M : Machine 4 := unpackMachine4 25091076677
noncomputable def c4487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32c0ccfcd3337ccdff340f1c3c4c3c00c3c3030c7c0d
noncomputable def c4487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff3c0ff3f3f3cc3f33fcf0ff
noncomputable def c4487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4487tl c4487tr
noncomputable def c4487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4487t⟩
theorem c4487tl_closed : every (GhostNGram.checkLocal c4487M c4487S 1) c4487tl.values = true := by
  decide +kernel
theorem c4487tr_closed : every (GhostNGram.checkLocal c4487M c4487S 1) c4487tr.values = true := by
  decide +kernel
theorem c4487t_closed : every (GhostNGram.checkLocal c4487M c4487S 1) c4487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4487tl c4487tr (by decide +kernel) c4487tl_closed c4487tr_closed
noncomputable def c4487 : VerifiedNonhalting4 := ⟨c4487M,
  GhostNGram.check_neverHalts c4487M c4487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4487t_closed)⟩
noncomputable def c4488M : Machine 4 := unpackMachine4 25091140677
noncomputable def c4488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c4488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff7c320fcfcff
noncomputable def c4488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4488tl c4488tr
noncomputable def c4488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4488t⟩
theorem c4488tl_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488tl.values = true := by
  decide +kernel
theorem c4488tr_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488tr.values = true := by
  decide +kernel
theorem c4488t_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4488tl c4488tr (by decide +kernel) c4488tl_closed c4488tr_closed
noncomputable def c4488 : VerifiedNonhalting4 := ⟨c4488M,
  GhostNGram.check_neverHalts c4488M c4488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4488t_closed)⟩
noncomputable def c4489M : Machine 4 := unpackMachine4 25091156677
noncomputable def c4489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcffdf0c80f100c0c3c33f43f3
noncomputable def c4489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4489t⟩
theorem c4489t_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489t.values = true := by
  decide +kernel
noncomputable def c4489 : VerifiedNonhalting4 := ⟨c4489M,
  GhostNGram.check_neverHalts c4489M c4489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4489t_closed)⟩
noncomputable def c4490M : Machine 4 := unpackMachine4 25350244677
noncomputable def c4490tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc03ff0c3fc303f3c0fcf0ff3c03c0c0f00ff0000c0c030300f0f03c
noncomputable def c4490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03b30cecc0c8f032fc0c830f1cc3c73ffcf3ff03ffc003c40ff1
noncomputable def c4490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c4490tll c4490tlr
noncomputable def c4490trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff33ffcc0ff3ccfccf3f30ffcf3fce3ff38f3ce0cf3b33ce0ff3833f3
noncomputable def c4490trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcfff0cfff33ff03ffc03ff30fff30fff03fc30ff3c3ffc3ff
noncomputable def c4490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c4490trl c4490trr
noncomputable def c4490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c4490tl c4490tr
noncomputable def c4490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30fc300), c4490t⟩
theorem c4490tll_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tll.values = true := by
  decide +kernel
theorem c4490tlr_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tlr.values = true := by
  decide +kernel
theorem c4490tl_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c4490tll c4490tlr (by decide +kernel) c4490tll_closed c4490tlr_closed
theorem c4490trl_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490trl.values = true := by
  decide +kernel
theorem c4490trr_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490trr.values = true := by
  decide +kernel
theorem c4490tr_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c4490trl c4490trr (by decide +kernel) c4490trl_closed c4490trr_closed
theorem c4490t_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c4490tl c4490tr (by decide +kernel) c4490tl_closed c4490tr_closed
noncomputable def c4490 : VerifiedNonhalting4 := ⟨c4490M,
  GhostNGram.check_neverHalts c4490M c4490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4490t_closed)⟩
noncomputable def c4491M : Machine 4 := unpackMachine4 25359844677
noncomputable def c4491tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf380ff13c0c8f0ce0cff03ffc000c00ff00c0f000f1
noncomputable def c4491tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc30ff00fffc3ff3ffcfc03f3c3ccf3f303fcfc0ff
noncomputable def c4491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c4491tl c4491tr
noncomputable def c4491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4491t⟩
theorem c4491tl_closed : every (GhostNGram.checkLocal c4491M c4491S 2) c4491tl.values = true := by
  decide +kernel
theorem c4491tr_closed : every (GhostNGram.checkLocal c4491M c4491S 2) c4491tr.values = true := by
  decide +kernel
theorem c4491t_closed : every (GhostNGram.checkLocal c4491M c4491S 2) c4491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c4491tl c4491tr (by decide +kernel) c4491tl_closed c4491tr_closed
noncomputable def c4491 : VerifiedNonhalting4 := ⟨c4491M,
  GhostNGram.check_neverHalts c4491M c4491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4491t_closed)⟩
noncomputable def c4492M : Machine 4 := unpackMachine4 25366244677
noncomputable def c4492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff00f10fc4f3c00c03f030f0cfc
noncomputable def c4492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffffceffcbc0ef3383f3
noncomputable def c4492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4492tl c4492tr
noncomputable def c4492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4492t⟩
theorem c4492tl_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492tl.values = true := by
  decide +kernel
theorem c4492tr_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492tr.values = true := by
  decide +kernel
theorem c4492t_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4492tl c4492tr (by decide +kernel) c4492tl_closed c4492tr_closed
noncomputable def c4492 : VerifiedNonhalting4 := ⟨c4492M,
  GhostNGram.check_neverHalts c4492M c4492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4492t_closed)⟩
noncomputable def c4493M : Machine 4 := unpackMachine4 25372644677
noncomputable def c4493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf20fc4032f0c8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff03cc3f333fff0ef33bc0e0038c0e3c3bfce
noncomputable def c4493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4493tl c4493tr
noncomputable def c4493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4493t⟩
theorem c4493tl_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tl.values = true := by
  decide +kernel
theorem c4493tr_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tr.values = true := by
  decide +kernel
theorem c4493t_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4493tl c4493tr (by decide +kernel) c4493tl_closed c4493tr_closed
noncomputable def c4493 : VerifiedNonhalting4 := ⟨c4493M,
  GhostNGram.check_neverHalts c4493M c4493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4493t_closed)⟩
noncomputable def c4494M : Machine 4 := unpackMachine4 25375844677
noncomputable def c4494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c4494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcf3f03fccffff383f3f03bf0ef338c3f
noncomputable def c4494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4494tl c4494tr
noncomputable def c4494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4494t⟩
theorem c4494tl_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494tl.values = true := by
  decide +kernel
theorem c4494tr_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494tr.values = true := by
  decide +kernel
theorem c4494t_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4494tl c4494tr (by decide +kernel) c4494tl_closed c4494tr_closed
noncomputable def c4494 : VerifiedNonhalting4 := ⟨c4494M,
  GhostNGram.check_neverHalts c4494M c4494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4494t_closed)⟩
noncomputable def c4495M : Machine 4 := unpackMachine4 25382244677
noncomputable def c4495tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf203b6f30aba80edbbc2aead9b6ef2b7c80edbcc000ad7a5632b7c800089c0000000060000035e9180000a000163337c800089c
noncomputable def c4495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d6e76cf2d8055cdafaa65d6e001f2daf9b8007cb601560000e0af988000382cdf2d9b6f3000000032810000f48ca040559dafaa6
noncomputable def c4495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2988414786508) c4495tll c4495tlr
noncomputable def c4495trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2001db1c00280076af000b36cdabeb7c80076c7000136bd20c00000ed7975d6f36cf2daf9bcdb3cb6000076bd20c000366d797
noncomputable def c4495trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6ed9b679d75b80ed9e7be6e03b679d75bb66d9e72aeb36cdb7eb7ccdb36df2aea76cdb7eb7c9db36dfcdf276cdb7f37ccdb36df
noncomputable def c4495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23008303575) c4495trl c4495trr
noncomputable def c4495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271588265142) c4495tl c4495tr
noncomputable def c4495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4db33b6736bced7b66d01dad7a40038000), (unpackWindows 8 3 5 0xcdf35be6f9baeb72aea02ac0028000), c4495t⟩
theorem c4495tll_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495tll.values = true := by
  decide +kernel
theorem c4495tlr_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495tlr.values = true := by
  decide +kernel
theorem c4495tl_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2988414786508) c4495tll c4495tlr (by decide +kernel) c4495tll_closed c4495tlr_closed
theorem c4495trl_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495trl.values = true := by
  decide +kernel
theorem c4495trr_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495trr.values = true := by
  decide +kernel
theorem c4495tr_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23008303575) c4495trl c4495trr (by decide +kernel) c4495trl_closed c4495trr_closed
theorem c4495t_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271588265142) c4495tl c4495tr (by decide +kernel) c4495tl_closed c4495tr_closed
noncomputable def c4495 : VerifiedNonhalting4 := ⟨c4495M,
  GhostNGram.check_neverHalts c4495M c4495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4495t_closed)⟩
noncomputable def c4496M : Machine 4 := unpackMachine4 25388644677
noncomputable def c4496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4cfc00c03f030f0ffc
noncomputable def c4496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbffe0fcfcff
noncomputable def c4496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4496tl c4496tr
noncomputable def c4496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4496t⟩
theorem c4496tl_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496tl.values = true := by
  decide +kernel
theorem c4496tr_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496tr.values = true := by
  decide +kernel
theorem c4496t_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4496tl c4496tr (by decide +kernel) c4496tl_closed c4496tr_closed
noncomputable def c4496 : VerifiedNonhalting4 := ⟨c4496M,
  GhostNGram.check_neverHalts c4496M c4496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4496t_closed)⟩
noncomputable def c4497M : Machine 4 := unpackMachine4 25391844677
noncomputable def c4497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f10fc7c3233f3cfc00c03f030f0ffc
noncomputable def c4497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c4497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4497tl c4497tr
noncomputable def c4497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4497t⟩
theorem c4497tl_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497tl.values = true := by
  decide +kernel
theorem c4497tr_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497tr.values = true := by
  decide +kernel
theorem c4497t_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4497tl c4497tr (by decide +kernel) c4497tl_closed c4497tr_closed
noncomputable def c4497 : VerifiedNonhalting4 := ⟨c4497M,
  GhostNGram.check_neverHalts c4497M c4497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4497t_closed)⟩
noncomputable def c4498M : Machine 4 := unpackMachine4 25398244677
noncomputable def c4498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3fffffbc3ef3f83f30fc4ffc03c4c3c00c03f033f3c32
noncomputable def c4498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4498t⟩
theorem c4498t_closed : every (GhostNGram.checkLocal c4498M c4498S 1) c4498t.values = true := by
  decide +kernel
noncomputable def c4498 : VerifiedNonhalting4 := ⟨c4498M,
  GhostNGram.check_neverHalts c4498M c4498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4498t_closed)⟩
noncomputable def c4499M : Machine 4 := unpackMachine4 25404644677
noncomputable def c4499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f1f0c8cfc00c03f030f0ffc
noncomputable def c4499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333fcffe33fbcfe0ffbffe
noncomputable def c4499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4499tl c4499tr
noncomputable def c4499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4499t⟩
theorem c4499tl_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499tl.values = true := by
  decide +kernel
theorem c4499tr_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499tr.values = true := by
  decide +kernel
theorem c4499t_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4499tl c4499tr (by decide +kernel) c4499tl_closed c4499tr_closed
noncomputable def c4499 : VerifiedNonhalting4 := ⟨c4499M,
  GhostNGram.check_neverHalts c4499M c4499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4499t_closed)⟩
noncomputable def c4500M : Machine 4 := unpackMachine4 25407844677
noncomputable def c4500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f83f30fc4ffc03c4c3c00c03f033f3c32
noncomputable def c4500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4500t⟩
theorem c4500t_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500t.values = true := by
  decide +kernel
noncomputable def c4500 : VerifiedNonhalting4 := ⟨c4500M,
  GhostNGram.check_neverHalts c4500M c4500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4500t_closed)⟩
noncomputable def c4501M : Machine 4 := unpackMachine4 25430244677
noncomputable def c4501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4cfc00c0c3c3cf0ffc
noncomputable def c4501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffffceffcbc0ef3383f3
noncomputable def c4501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4501tl c4501tr
noncomputable def c4501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4501t⟩
theorem c4501tl_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501tl.values = true := by
  decide +kernel
theorem c4501tr_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501tr.values = true := by
  decide +kernel
theorem c4501t_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4501tl c4501tr (by decide +kernel) c4501tl_closed c4501tr_closed
noncomputable def c4501 : VerifiedNonhalting4 := ⟨c4501M,
  GhostNGram.check_neverHalts c4501M c4501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4501t_closed)⟩
noncomputable def c4502M : Machine 4 := unpackMachine4 25436644677
noncomputable def c4502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff200cbc32fcc8ffc03c4f3c00c0c3c33f03f1
noncomputable def c4502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc0f30fcccfffc3bcce303bc0e3c3bfce
noncomputable def c4502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4502tl c4502tr
noncomputable def c4502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4502t⟩
theorem c4502tl_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502tl.values = true := by
  decide +kernel
theorem c4502tr_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502tr.values = true := by
  decide +kernel
theorem c4502t_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4502tl c4502tr (by decide +kernel) c4502tl_closed c4502tr_closed
noncomputable def c4502 : VerifiedNonhalting4 := ⟨c4502M,
  GhostNGram.check_neverHalts c4502M c4502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4502t_closed)⟩
noncomputable def c4503M : Machine 4 := unpackMachine4 25439844677
noncomputable def c4503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffc83f1f0cbf3233f0ffc00c0c3c3cf00f1
noncomputable def c4503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fccc3ffc3bcceff38f3f
noncomputable def c4503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4503tl c4503tr
noncomputable def c4503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4503t⟩
theorem c4503tl_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503tl.values = true := by
  decide +kernel
theorem c4503tr_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503tr.values = true := by
  decide +kernel
theorem c4503t_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4503tl c4503tr (by decide +kernel) c4503tl_closed c4503tr_closed
noncomputable def c4503 : VerifiedNonhalting4 := ⟨c4503M,
  GhostNGram.check_neverHalts c4503M c4503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4503t_closed)⟩
noncomputable def c4504M : Machine 4 := unpackMachine4 25452644677
noncomputable def c4504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83f3f3ffc3e0fc7c323ff003030f0cfc03c7cfe
noncomputable def c4504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4504t⟩
theorem c4504t_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504t.values = true := by
  decide +kernel
noncomputable def c4504 : VerifiedNonhalting4 := ⟨c4504M,
  GhostNGram.check_neverHalts c4504M c4504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4504t_closed)⟩
noncomputable def c4505M : Machine 4 := unpackMachine4 25455844677
noncomputable def c4505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffe03fccf0323c3f8f3fe0fff000f1000c0303c0cff00ff1
noncomputable def c4505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c4505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c4505tl c4505tr
noncomputable def c4505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4505t⟩
theorem c4505tl_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505tl.values = true := by
  decide +kernel
theorem c4505tr_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505tr.values = true := by
  decide +kernel
theorem c4505t_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c4505tl c4505tr (by decide +kernel) c4505tl_closed c4505tr_closed
noncomputable def c4505 : VerifiedNonhalting4 := ⟨c4505M,
  GhostNGram.check_neverHalts c4505M c4505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4505t_closed)⟩
noncomputable def c4506M : Machine 4 := unpackMachine4 25462244677
noncomputable def c4506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff0fffffef0fbcfe0fcc0f10fc4cfc00c0c3c3ff3c32
noncomputable def c4506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4506t⟩
theorem c4506t_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506t.values = true := by
  decide +kernel
noncomputable def c4506 : VerifiedNonhalting4 := ⟨c4506M,
  GhostNGram.check_neverHalts c4506M c4506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4506t_closed)⟩
noncomputable def c4507M : Machine 4 := unpackMachine4 25468644677
noncomputable def c4507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f1f0c8ffc00c0c3c33f00f1
noncomputable def c4507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333fcffe33fbcfe0ffbffe
noncomputable def c4507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4507tl c4507tr
noncomputable def c4507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4507t⟩
theorem c4507tl_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tl.values = true := by
  decide +kernel
theorem c4507tr_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tr.values = true := by
  decide +kernel
theorem c4507t_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4507tl c4507tr (by decide +kernel) c4507tl_closed c4507tr_closed
noncomputable def c4507 : VerifiedNonhalting4 := ⟨c4507M,
  GhostNGram.check_neverHalts c4507M c4507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4507t_closed)⟩
noncomputable def c4508M : Machine 4 := unpackMachine4 25471844677
noncomputable def c4508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfcfefff8cfff0c80f10fc4cfc00c0c3c3ff3c3e
noncomputable def c4508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4508t⟩
theorem c4508t_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508t.values = true := by
  decide +kernel
noncomputable def c4508 : VerifiedNonhalting4 := ⟨c4508M,
  GhostNGram.check_neverHalts c4508M c4508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4508t_closed)⟩
noncomputable def c4509M : Machine 4 := unpackMachine4 25475044677
noncomputable def c4509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333ffc3200c0c3c03c43f2
noncomputable def c4509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4509t⟩
theorem c4509t_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509t.values = true := by
  decide +kernel
noncomputable def c4509 : VerifiedNonhalting4 := ⟨c4509M,
  GhostNGram.check_neverHalts c4509M c4509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4509t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
