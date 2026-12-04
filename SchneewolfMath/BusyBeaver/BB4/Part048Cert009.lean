import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1023M : Machine 4 := unpackMachine4 16319028407
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd00f4c3d0000c0000c7c3d
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0ff8ffe30f80fe33f83f3
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 18047028407
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f8f0fe003c8f03dfc0f4303efc0c400313c0c4300000003c000fc000003d
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cffff03f003fc303f3c00ff0033c0fc30ff
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 18111028407
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0f40f2c3cb0310000c0000c403d
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f30fbc3ef00fc3f
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 18687028407
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fbf0fe003c8303e0c3f8003d3c0f7f000000003000000c7f03d
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3fc03ff0cffc00ff0c3fcf03ffc0cc303ffc0fcf0ff
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 18751028407
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03f8ffdf0f4cfd03cbc3100f7c000000c0000c4c3d
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc33f3f83fe0fcc0ff
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 21823028427
noncomputable def c1028tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb52c002291005b2233a44a5a8000108005b0008a44b2ec002291296580004202da80001080b6580004200000000040000280004085d96000108176a0000420
noncomputable def c1028tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x176a0111b4ca5a80446d317658111b4ca5960446d30b6a0111b4cb52d38ce9100028111b4cb52c88ce91005b4e33a44b2ed38ce910b658111b4c
noncomputable def c1028tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3073890269764) c1028tlll c1028tllr
noncomputable def c1028tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x88cde540004e33795000088cca040004e3328100000021e5576a4671b4ca5a919c6d32965c671b4c2d9719c6d31765c671b4c2da919c6d300000002281
noncomputable def c1028tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cbb00085d1b52c0021746cbb4e337adb52d38cdeb405b00085d1b2ec88cdeb6d4b22337adb2ec0021eb6d4b00087ad016c88cdeb405b4e337ad
noncomputable def c1028tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24427661229) c1028tlrl c1028tlrr
noncomputable def c1028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744954700) c1028tll c1028tlr
noncomputable def c1028trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb51a00222f8003a2338be000e00222f805680088beb2da00222fad4b4e335d10000043ce0805b4e335d1b2ec88cd746d4b22335d1b2ed38cd744000466f382
noncomputable def c1028trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2965810f6da2da8043db68002810f6da2d96043db69765810f6da015b38ce2facb6ce338beb2da88ce2fad46a2338be000f38ce2fad46ce338be
noncomputable def c1028trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23255529662) c1028trll c1028trlr
noncomputable def c1028trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa04466dcb6581119b7a5a919bdb68000011199f000119c667e965c66f6da2da919bdb68b65c66f6daa5a8043db68002c66f6da5d9719bdb6976a466f6da
noncomputable def c1028trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x176a46719b7a5a919c66dd765c6719b7a59719c66dcb6a46719b7a5a804466dc002c6719b7a59604466dcb6a01119b75da804466dcb65c6719b7
noncomputable def c1028trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1607795284407) c1028trrl c1028trrr
noncomputable def c1028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1609003235034) c1028trl c1028trr
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24463488465) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2719a2338ce204440040000), (unpackWindows 11 3 5 0x16a5acbb00b6a5a8bb50b6a52cb5d965b2c0028000), c1028t⟩
theorem c1028tlll_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlll.values = true := by
  decide +kernel
theorem c1028tllr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tllr.values = true := by
  decide +kernel
theorem c1028tll_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3073890269764) c1028tlll c1028tllr (by decide +kernel) c1028tlll_closed c1028tllr_closed
theorem c1028tlrl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlrl.values = true := by
  decide +kernel
theorem c1028tlrr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlrr.values = true := by
  decide +kernel
theorem c1028tlr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24427661229) c1028tlrl c1028tlrr (by decide +kernel) c1028tlrl_closed c1028tlrr_closed
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744954700) c1028tll c1028tlr (by decide +kernel) c1028tll_closed c1028tlr_closed
theorem c1028trll_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trll.values = true := by
  decide +kernel
theorem c1028trlr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trlr.values = true := by
  decide +kernel
theorem c1028trl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23255529662) c1028trll c1028trlr (by decide +kernel) c1028trll_closed c1028trlr_closed
theorem c1028trrl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trrl.values = true := by
  decide +kernel
theorem c1028trrr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trrr.values = true := by
  decide +kernel
theorem c1028trr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1607795284407) c1028trrl c1028trrr (by decide +kernel) c1028trrl_closed c1028trrr_closed
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1609003235034) c1028trl c1028trr (by decide +kernel) c1028trl_closed c1028trr_closed
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24463488465) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 21823028447
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff40f2c0f70fd0ff40310fc4ccc0000c003f3003d
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff80ff33fccfef3f8c3e0fc8ff2f0f8ffe
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 21823028627
noncomputable def c1030tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x17bb42dafaac017bb00008aacdd7bb00008aaceefbb00008aacaf77500000420df77500000420000000000010000005000004082f77500000420017bb00000420
noncomputable def c1030tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xeeebd5b5ebdb4eeebd0010bdb42f77d0010bdb4000bd5b5ebdb4eefbb7adafaaceefbb42dafaac017bb7adafaacdd7bb7adafaac000bd0010bdb4
noncomputable def c1030tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3896373977741996) c1030tlll c1030tllr
noncomputable def c1030tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x56bd6deccdf7756bd6debc017bb6bd6debc000050216decc017bb0216debc2f7756bd6debc2f7750216debcaf7750216debcdf7750216debcaf7756bd6debc
noncomputable def c1030tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6bef92810000042db3281000007adb328100000022f9281000055b5f7ee4000bd42dafddc000bd7adafddc0000500117ee40000000002281
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 811748855260) c1030tlrl c1030tlrr
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 835067729329588) c1030tll c1030tlr
noncomputable def c1030trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xdd7bb7adaf5d5dd7bb42daf5d5eefbb42daf5d5017bb7adaf5d5dd7bb000085d5eefbb000085d50000042daf895000007adaf895017bb000085d5017bb42daf5d5
noncomputable def c1030trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbd0010b6ee0000700008bc60000742dafbc6000077adafbc60000000111382000bd000085ed000bd42daf5ed000bd7adaf5ed000005b5f1382
noncomputable def c1030trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4204238173042133) c1030trll c1030trlr
noncomputable def c1030trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x5b5f7c9f000000216d997000006bd6d9970000000117c9f2f77d5b5eb6ee000050010b6f62f77d0010b6ee000bd5b5eb6eeeeebd5b5eb6ee000055b5eb6f6
noncomputable def c1030trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x17bb6bd6d7f72f7756bd6d7f7af7756bd6d7f7df7756bd6d7f7017bb0216d7f72f7750216d7f7af7750216d7f7df7750216d7f7000056bd6d7f7
noncomputable def c1030trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21509887991) c1030trrl c1030trrr
noncomputable def c1030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4203145191274222) c1030trl c1030trr
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34965) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x5b5f7001177adaf42daf6bd6d0216d5b5eb0010b0000800000), (unpackWindows 11 4 5 0x2f77deeebd000bdeefbbdd7bb017bbdf775af7752f7750000500000), c1030t⟩
theorem c1030tlll_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030tlll.values = true := by
  decide +kernel
theorem c1030tllr_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030tllr.values = true := by
  decide +kernel
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3896373977741996) c1030tlll c1030tllr (by decide +kernel) c1030tlll_closed c1030tllr_closed
theorem c1030tlrl_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030tlrl.values = true := by
  decide +kernel
theorem c1030tlrr_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030tlrr.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 811748855260) c1030tlrl c1030tlrr (by decide +kernel) c1030tlrl_closed c1030tlrr_closed
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 835067729329588) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030trll_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030trll.values = true := by
  decide +kernel
theorem c1030trlr_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030trlr.values = true := by
  decide +kernel
theorem c1030trl_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4204238173042133) c1030trll c1030trlr (by decide +kernel) c1030trll_closed c1030trlr_closed
theorem c1030trrl_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030trrl.values = true := by
  decide +kernel
theorem c1030trrr_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030trrr.values = true := by
  decide +kernel
theorem c1030trr_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21509887991) c1030trrl c1030trrr (by decide +kernel) c1030trrl_closed c1030trrr_closed
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4203145191274222) c1030trl c1030trr (by decide +kernel) c1030trl_closed c1030trr_closed
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 3) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34965) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 21823028647
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3efff40f233fbc3d0fc403d3ff00003000cfc00c7cfd
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 21823028667
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc803d0ff40f23ff00310000c0033f03f1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 1301588407
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300f00fc030c0f00030000030003003300
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f03c80ce303cc3d30c4f3100f4f3d
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 1304788407
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc000c7f00c300cc0f00330000030003000f00
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0f20338c0f30f433d0cc4f3100f4f3d
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 1499988407
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c4031c303cc0c0c73003c00c000003000f003f00
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c3200cb032f0cbc3d3cf703dfcc403d30f7f3d
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1035tll c1035tlr
noncomputable def c1035trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0efc3830e303bc0ecc3bcf2003b0f2fcc80f233cb00e
noncomputable def c1035trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3cc0f330fcc3f03fc033c0fccec338cce300ff03
noncomputable def c1035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1035trl c1035trr
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035trl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035trl.values = true := by
  decide +kernel
theorem c1035trr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035trr.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1035trl c1035trr (by decide +kernel) c1035trl_closed c1035trr_closed
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 1563988407
noncomputable def c1036tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c1036tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc7c310cc70313303cc000c4c31
noncomputable def c1036tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c1036tlll c1036tllr
noncomputable def c1036tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433dccf4c3dfcc403dc0f7c3d
noncomputable def c1036tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1036tlrl c1036tlrr
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1036tll c1036tlr
noncomputable def c1036trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef03800ec3c8cf2f3cb00e
noncomputable def c1036trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcce000f0ce3c3bf0e0338cce
noncomputable def c1036trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1036trll c1036trlr
noncomputable def c1036trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30cf03f00c303cc0ff03
noncomputable def c1036trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f003f00f303c30f
noncomputable def c1036trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1036trrl c1036trrr
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036tlll_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tlll.values = true := by
  decide +kernel
theorem c1036tllr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tllr.values = true := by
  decide +kernel
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c1036tlll c1036tllr (by decide +kernel) c1036tlll_closed c1036tllr_closed
theorem c1036tlrl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tlrl.values = true := by
  decide +kernel
theorem c1036tlrr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tlrr.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1036tlrl c1036tlrr (by decide +kernel) c1036tlrl_closed c1036tlrr_closed
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trll_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trll.values = true := by
  decide +kernel
theorem c1036trlr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trlr.values = true := by
  decide +kernel
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1036trll c1036trlr (by decide +kernel) c1036trll_closed c1036trlr_closed
theorem c1036trrl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trrl.values = true := by
  decide +kernel
theorem c1036trrr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trrr.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1036trrl c1036trrr (by decide +kernel) c1036trrl_closed c1036trrr_closed
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 1755988407
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7f00c303cc0f00330000030003000f00
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0ce330cc0f3cf433200f4c3d0cf40f2
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 1883988407
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4cc003030c0f3033003c00c000003000f003f00
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f0338cc3303cf3d0cc8c3d3cc403d0cf40f2
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 2139988407
noncomputable def c1039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7f00c303cc0f00330000030003000f00
noncomputable def c1039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbf3d00cbc3230f7c3d3cc7f3100f4f3d
noncomputable def c1039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1039tll c1039tlr
noncomputable def c1039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338f0efc380ce303bc0e03cbcf2003830e
noncomputable def c1039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ffccccf330cfc333ccfcf3
noncomputable def c1039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1039trl c1039trr
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tll_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tll.values = true := by
  decide +kernel
theorem c1039tlr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tlr.values = true := by
  decide +kernel
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1039tll c1039tlr (by decide +kernel) c1039tll_closed c1039tlr_closed
theorem c1039trl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039trl.values = true := by
  decide +kernel
theorem c1039trr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039trr.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1039trl c1039trr (by decide +kernel) c1039trl_closed c1039trr_closed
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 2203988407
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f00c303cc0f00330000030003000f00
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0f4f3dfcf403df0c4f31fcc4c3d
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1040tll c1040tlr
noncomputable def c1040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bf0e0338ccef03830e03c800e3038f0e
noncomputable def c1040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ccf3f0ccf33fccfcf3
noncomputable def c1040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1040trl c1040trr
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040trl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trl.values = true := by
  decide +kernel
theorem c1040trr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trr.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1040trl c1040trr (by decide +kernel) c1040trl_closed c1040trr_closed
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 1375188407
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30003103030c033033003c00c000003000f003f00
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0f2033830330f433d0cc4f3100f4f3d
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 1503188407
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f30f40f2033803130c4c000003000f00003d
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 1567188407
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f0c0c0f203380c300f403130c4c000003000f000c3d
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 1695188407
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f00c303cc0f00330000030003000f00
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0338303303cf3d3cc403d30f40f2
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 1759188407
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f00c303cc0f00330000030003000f00
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0338303303cf3d3cc403d30f40f2
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 1823188407
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c303cc000c73003c00c000003000f003f00
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f300c3033c0c00e033803230f4f3d03c8003
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 1887188407
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f00c303cc0f00330000030003000f00
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0030c0cc0f3cf40f23cc403d30f40ce
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 2015188407
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc000c7f00c300cc0f00330000030003000f00
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0ce0cccc0f0cf4f3d3cc403d30f40f2
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 2143188407
noncomputable def c1049tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f00fc03c0000030003003300
noncomputable def c1049tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4c313303cc000c7c31
noncomputable def c1049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c1049tll c1049tlr
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0ff338333f03c0ce03c8cf23cf4c3df0f433dfcf4cce
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tll_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tll.values = true := by
  decide +kernel
theorem c1049tlr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tlr.values = true := by
  decide +kernel
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c1049tll c1049tlr (by decide +kernel) c1049tll_closed c1049tlr_closed
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 2207188407
noncomputable def c1050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f00fc03c0000030003003300
noncomputable def c1050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4c313303cc000c7c31
noncomputable def c1050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c1050tll c1050tlr
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f0ccccf3f03ccce03c80ce3cf4c3df0f433dfcf7cce
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1050t⟩
theorem c1050tll_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tll.values = true := by
  decide +kernel
theorem c1050tlr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tlr.values = true := by
  decide +kernel
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c1050tll c1050tlr (by decide +kernel) c1050tll_closed c1050tlr_closed
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 2335188407
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30003103030c033033003c00c000003000f003f00
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0f2033833330f433d0cc4f3100f4f3d
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 2463188407
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f00c303cc0f00330000030003000f00
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0338333303cf3d3cc403d30f40f2
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 2527188407
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff00031c303cc0cf033003c00c000003000f003f00
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c33303cc3f33cf40f23cc403d30f40ce
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 2411988407
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd00f4c3df0f403130c4c000003000f003c31
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33303c3fe3ffbffe03f8cfe03c8c3ef0fbcfe
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 1333588407
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c03f03cc0c300cc00f033003c00c000003000f003f00
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3cf40f203f803d30f433100c4c313cc433d
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 1336788487
noncomputable def c1056tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d2a8000420aaea0001080b2a80004202aea0001082b27000042001ea0001081cba80004202c9c0001081cb70000420aadc000108007700004200000000040000280004082adc0001081d270000420
noncomputable def c1056tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b2a810d9442caa0436511d2a810d94472ea043651007a810d9442aea0436512aba810d944749c0436512ab7010d9442c9c0436510ab7010d944000a0436510077010d94472dc0436512b27010d944
noncomputable def c1056tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2966346007584) c1056tllll c1056tlllr
noncomputable def c1056tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x228174aad8b6512b2ab62d944aaead8b6510abab62d94472ead8b6510b2ab62d944ac9cd8b6510b27362d944749cd8b6511cb7362d94401dcd8b6510ab7362d944aadcd8b651007ab62d944
noncomputable def c1056tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1640022ae4ee90008ab95d560022ae64e58008ab93d560022ae65558008ab93b960022ae40038008ab901560022ae400021b1695000116c4a040000008695000116c5a556e58008ab9
noncomputable def c1056tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35328641) c1056tllrl c1056tllrr
noncomputable def c1056tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727898436) c1056tlll c1056tllr
noncomputable def c1056tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16e921b1ab9016486c6ae4ee921b1ab95d5686c6ae64e5a1b1ab93d5686c6ae6555a1b1ab93b9686c6ae4003a1b1ab9015686c6ae57590008ab993a40022ae4f590008ab995640022ae56e5a1b1ab9
noncomputable def c1056tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24e945b1ab93ba516c6ae56e945b1ab9955716c6ae4f55c5b1ab95d5716c6ae405945b1ab95b9716c6ae4055c5b1ab93b9716c6ae655921b1ab93d6486c6ae575921b1ab9000f16c6ae64e5c5b1ab9
noncomputable def c1056tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2536481954489) c1056tlrll c1056tlrlr
noncomputable def c1056tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf5900086d55ba40021b564e900086d501640021b5575580086d595560021b54ee900086d593960021b54ee580086d55b960021b5400380086d55d6516c6ae655945b1ab901560021b54f5580086d5
noncomputable def c1056tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x93a486c5b54f5921b16d53ba486c5b56555a1b16d5016486c5b556e921b16d53d5686c5b556e5a1b16d5939686c5b54055a1b16d595640021b54003a1b16d53b9686c5b55755a1b16d5
noncomputable def c1056tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604438755029) c1056tlrrl c1056tlrrr
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054755986105) c1056tlrl c1056tlrr
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1574373984953) c1056tll c1056tlr
noncomputable def c1056trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x175945b16d593a516c5b54f5945b16d53ba516c5b56555c5b16d5016516c5b556e945b16d53d5716c5b556e5c5b16d5939716c5b54055c5b16d5956486c5b54003c5b16d53b9716c5b55755c5b16d5
noncomputable def c1056trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cba810d8ae01ea04362b8aba810d8ae749c04362baab7010d8ae2c9c04362bab27010d8ae2adc04362b8002810d8ae01dc04362b8000010d89e00000434e08000362d3820000d8b6279cb7010d8ae
noncomputable def c1056trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566584473301) c1056trlll c1056trllr
noncomputable def c1056trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2abab62d8ae2aead8b62b9cbab62d8aeac9cd8b62b8b27362d8ae749cd8b62b807ab62d8ae72dcd8b62b8077362d8ae2adcd8b62bab2a810d8ae2caa04362b9d2a810d8ae000ad8b62baab7362d8ae
noncomputable def c1056trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x72ea043572aaba810d5ca01ea0435729d27010d5caac9c0435728aba810d5caaadc0435728ab7010d5ca72dc0435728002810d5ca74aad8b62bab2ab62d8ae01dc0435728b27010d5ca
noncomputable def c1056trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767379560622) c1056trlrl c1056trlrr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936282339502) c1056trll c1056trlr
noncomputable def c1056trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb2ab62d5ca72ead8b572aabab62d5ca01ead8b5729d27362d5caac9cd8b5728abab62d5caaadcd8b5728ab7362d5ca72dcd8b5728002b62d5ca74aa043572ab2a810d5ca01dcd8b5728b27362d5ca
noncomputable def c1056trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1759000873793a40021cdcf5900087373ba40021cde555800873701640021cdd6e900087373d560021cdd6e5800873793960021cdc0558008737acaad8b572800380087373b960021cdd7558008737
noncomputable def c1056trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2004330141130) c1056trrll c1056trrlr
noncomputable def c1056trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x255921b17373d6486c5cdd75921b17375ba486c5cdc05921b17373ba486c5cde4e921b17375d5686c5cde4e5a1b17373d5686c5cdcee5a1b1737000e86c5cdc055a1b17375b9686c5cde555a1b1737
noncomputable def c1056trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d6516c5cde55945b173793a516c5cdcee945b17375ba516c5cdcf5945b1737955716c5cdcf55c5b17375d5716c5cdd6e5c5b1737015716c5cdcee5c5b1737939716c5cdc05945b1737
noncomputable def c1056trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1012602679) c1056trrrl c1056trrrr
noncomputable def c1056trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566511429431) c1056trrl c1056trrr
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767323854282) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604474050261) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d8a1b16c5a04340040000), (unpackWindows 31 3 5 0x15955d2a9655aaeae5d4aba80f59564bac8f5949d25ba47748059564e749c593aab7396e2adc03ba555aeab3d57272d6e59dcb0156001c0028000), c1056t⟩
theorem c1056tllll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tllll.values = true := by
  decide +kernel
theorem c1056tlllr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlllr.values = true := by
  decide +kernel
theorem c1056tlll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2966346007584) c1056tllll c1056tlllr (by decide +kernel) c1056tllll_closed c1056tlllr_closed
theorem c1056tllrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tllrl.values = true := by
  decide +kernel
theorem c1056tllrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tllrr.values = true := by
  decide +kernel
theorem c1056tllr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35328641) c1056tllrl c1056tllrr (by decide +kernel) c1056tllrl_closed c1056tllrr_closed
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727898436) c1056tlll c1056tllr (by decide +kernel) c1056tlll_closed c1056tllr_closed
theorem c1056tlrll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrll.values = true := by
  decide +kernel
theorem c1056tlrlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrlr.values = true := by
  decide +kernel
theorem c1056tlrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2536481954489) c1056tlrll c1056tlrlr (by decide +kernel) c1056tlrll_closed c1056tlrlr_closed
theorem c1056tlrrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrrl.values = true := by
  decide +kernel
theorem c1056tlrrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrrr.values = true := by
  decide +kernel
theorem c1056tlrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604438755029) c1056tlrrl c1056tlrrr (by decide +kernel) c1056tlrrl_closed c1056tlrrr_closed
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054755986105) c1056tlrl c1056tlrr (by decide +kernel) c1056tlrl_closed c1056tlrr_closed
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1574373984953) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trlll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trlll.values = true := by
  decide +kernel
theorem c1056trllr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trllr.values = true := by
  decide +kernel
theorem c1056trll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566584473301) c1056trlll c1056trllr (by decide +kernel) c1056trlll_closed c1056trllr_closed
theorem c1056trlrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trlrl.values = true := by
  decide +kernel
theorem c1056trlrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trlrr.values = true := by
  decide +kernel
theorem c1056trlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767379560622) c1056trlrl c1056trlrr (by decide +kernel) c1056trlrl_closed c1056trlrr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936282339502) c1056trll c1056trlr (by decide +kernel) c1056trll_closed c1056trlr_closed
theorem c1056trrll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrll.values = true := by
  decide +kernel
theorem c1056trrlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrlr.values = true := by
  decide +kernel
theorem c1056trrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2004330141130) c1056trrll c1056trrlr (by decide +kernel) c1056trrll_closed c1056trrlr_closed
theorem c1056trrrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrrl.values = true := by
  decide +kernel
theorem c1056trrrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrrr.values = true := by
  decide +kernel
theorem c1056trrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1012602679) c1056trrrl c1056trrrr (by decide +kernel) c1056trrrl_closed c1056trrrr_closed
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566511429431) c1056trrl c1056trrr (by decide +kernel) c1056trrl_closed c1056trrr_closed
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767323854282) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604474050261) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 1336788567
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc00c4c0cc303cc03c333003c00c000003000f003f00
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f00f833e03f8c3d3cf43f13cc40f100f40f2
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 1336788587
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc00c4cc003030c0f3033003c00c000003000f003f00
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f03c80fe303cc3d0cf43f10cc4f3100f4f3d
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 1336788667
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403130c43f1f000cfc00030003000ffc
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff3f83fefffbc3e33f4ffd03c80fe
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
