import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2772M : Machine 4 := unpackMachine4 12389471217
noncomputable def c2772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcbf33200fc833323c337f0cdccccb00cdc03c400cdfc0c000300c0c33030003c7c0cd
noncomputable def c2772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33fc30f0c33c030f3c3cff0f3c0c3cfc33c30cfcc33fc0f8003ec00fbc03e030cffc33
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c2772t⟩
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tl.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tr.values = true := by
  decide +kernel
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 12389479217
noncomputable def c2773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbcf20fc8f3230cbc32fcc8fcd3337ccdf3c0030f0c3f3003c7fcd
noncomputable def c2773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccffc3f0cf0c3cc0ff03f30f003ff33f3cfc3300ccc333ccf00f
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2773t⟩
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tl.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tr.values = true := by
  decide +kernel
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 12389503217
noncomputable def c2774tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3af8e25893d4efb89624f53be8003b2d8be2000ecb7af88003b2d8be389624f4000625828100012c4b0977d5800018000000000601f1580001800000000ca040005b12c25
noncomputable def c2774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9ddb12c75027601db1d40048ed896ddf5e01db114004e25896d02772c4b1d5f17db12c45df5f6c4b115f17cb12c45ebe23b624f53be8ed893ddf5f2c4b115f178076c45
noncomputable def c2774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403183987005) c2774tll c2774tlr
noncomputable def c2774trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22f880767e2ebe201d9f8baf8db127e24efb2c49f8a2f8db127e24efb6c49f88004cb0cdd28be32c49f893be800058e00012c14e0a2f8800058e001201b374baf8cb127e2
noncomputable def c2774trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdf5e3b6232df1780038db7c5f896232f7d7e2588cb7c5e3b6232c0004b0ca1f0276000facc003e2586170001865120c0038003617000001b287c09de258eb3
noncomputable def c2774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14238851) c2774trl c2774trr
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xed8c4b001dad894b12961801b00018000), (unpackWindows 8 3 5 0x4efa04efaf8c5f1df5ef8bc0048000), c2774t⟩
theorem c2774tll_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tll.values = true := by
  decide +kernel
theorem c2774tlr_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tlr.values = true := by
  decide +kernel
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403183987005) c2774tll c2774tlr (by decide +kernel) c2774tll_closed c2774tlr_closed
theorem c2774trl_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774trl.values = true := by
  decide +kernel
theorem c2774trr_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774trr.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14238851) c2774trl c2774trr (by decide +kernel) c2774trl_closed c2774trr_closed
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 12389519217
noncomputable def c2775tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137c800058e001201b2f0b37c800392d00000194e0b377800058e0000000ca07377800392d00000000602ef58000180be56000060137c800392d
noncomputable def c2775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000d85f37c8072bd20000364120c00052144834df32a42f4b37cca90bd24df30a42f4b37cc290bd200132a42f4937c8072bd2
noncomputable def c2775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1277758418) c2775tll c2775tlr
noncomputable def c2775trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13485217c09b8e54cc3be6e395330ef9b80037cbbe6e01ca8fc09bd214cc300010a4289c0004a90a27026e000f2cef9bd214cc3
noncomputable def c2775trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6e01ca99c09bca90a67be6f2a4299c09b8072a67cdf2395217c09bc290a67cdf3485217c0048e5485f4df2395217ef9bc290a67
noncomputable def c2775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339176339551) c2775trl c2775trr
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 444447) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ca948500394a90852001b00018000), (unpackWindows 7 3 5 0x19be537cdf37026f9bbc0048000), c2775t⟩
theorem c2775tll_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tll.values = true := by
  decide +kernel
theorem c2775tlr_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tlr.values = true := by
  decide +kernel
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1277758418) c2775tll c2775tlr (by decide +kernel) c2775tll_closed c2775tlr_closed
theorem c2775trl_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775trl.values = true := by
  decide +kernel
theorem c2775trr_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775trr.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339176339551) c2775trl c2775trr (by decide +kernel) c2775trl_closed c2775trr_closed
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 444447) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 12389551217
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cffc0f80c333c3cff0fd0ccc800f1000c3f0303c3f403f2
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 12389559217
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf2f0cbffd30c8f32f3f40f133f7f3000c3c30f3c0ffd
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3fc0f0c3ff0f003ff33f3cc033f0fbf3ef0ccc0f
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 12389599217
noncomputable def c2778tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x139d800058e49d20000e0b794800038200000194e0939d8003aad000000006033b580001800000000ca0779d8003aad
noncomputable def c2778tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e772b4b36b79d8e12cda00132b4b36b79d8192cdade76000f308004806ecca4e76064b36939d8e12cda
noncomputable def c2778tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821849808050) c2778tlll c2778tllr
noncomputable def c2778tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcef2000120ce938000483ca4e000120d39d8075cda00135b4b36939dd6d2cdade775b4b36b79d8075cda
noncomputable def c2778tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcef2003372c00056d2b270272000f6ec000006e91f0001695920f3bc800060f000e000dc5c0004ad2b27
noncomputable def c2778tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14492803) c2778tlrl c2778tlrr
noncomputable def c2778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821928262874) c2778tll c2778tlr
noncomputable def c2778trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcef23adb72f3bcda56dcb02723adb72f3bcc256dcb0272c95b72f3bcb256dcb0273095b72c09cda56dcb
noncomputable def c2778trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13095a59d39db256967de76c95a59f79d80709674e76003259f79d800c9674e7601c259c004b256967
noncomputable def c2778trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555293411415) c2778trll c2778trlr
noncomputable def c2778trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x272064adbd39d8eb6967de763ada59f79dda56967de77095a59c004da569674e77695a59c0048eb6967
noncomputable def c2778trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcef201d6dbf3bcd6d2b6f027201d6dbf3bccad2b6f0272384adbf3bc8e12b6f02732b4adbc09cd6d2b6f
noncomputable def c2778trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555295046511) c2778trrl c2778trrr
noncomputable def c2778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1348018202983) c2778trl c2778trr
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555293859275) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x75b5a5684acc95803ad6d295a438480c9007000dc00300018000), (unpackWindows 10 3 5 0x379da73bcef204e7794a4e90013949ce938000), c2778t⟩
theorem c2778tlll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlll.values = true := by
  decide +kernel
theorem c2778tllr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tllr.values = true := by
  decide +kernel
theorem c2778tll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821849808050) c2778tlll c2778tllr (by decide +kernel) c2778tlll_closed c2778tllr_closed
theorem c2778tlrl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlrl.values = true := by
  decide +kernel
theorem c2778tlrr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlrr.values = true := by
  decide +kernel
theorem c2778tlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14492803) c2778tlrl c2778tlrr (by decide +kernel) c2778tlrl_closed c2778tlrr_closed
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821928262874) c2778tll c2778tlr (by decide +kernel) c2778tll_closed c2778tlr_closed
theorem c2778trll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trll.values = true := by
  decide +kernel
theorem c2778trlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trlr.values = true := by
  decide +kernel
theorem c2778trl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555293411415) c2778trll c2778trlr (by decide +kernel) c2778trll_closed c2778trlr_closed
theorem c2778trrl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trrl.values = true := by
  decide +kernel
theorem c2778trrr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trrr.values = true := by
  decide +kernel
theorem c2778trr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555295046511) c2778trrl c2778trrr (by decide +kernel) c2778trrl_closed c2778trrr_closed
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1348018202983) c2778trl c2778trr (by decide +kernel) c2778trl_closed c2778trr_closed
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555293859275) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 12405447237
noncomputable def c2779tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc0f330cccc300cc333000cc0300f000c03300fc030c
noncomputable def c2779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2f0c8f32fcc83f1cfc40f13f33fccc3c4c32
noncomputable def c2779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2779tll c2779tlr
noncomputable def c2779trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf3c0ccc33f0cfcfefffbc3e3fcbff2fcf8033
noncomputable def c2779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c30fcc3cc0f003f00ff03cf0f
noncomputable def c2779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2779trl c2779trr
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2779t⟩
theorem c2779tll_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tll.values = true := by
  decide +kernel
theorem c2779tlr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tlr.values = true := by
  decide +kernel
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2779tll c2779tlr (by decide +kernel) c2779tll_closed c2779tlr_closed
theorem c2779trl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779trl.values = true := by
  decide +kernel
theorem c2779trr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779trr.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2779trl c2779trr (by decide +kernel) c2779trl_closed c2779trr_closed
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 12405447337
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230cbccc03c7c32fc3030c3c30c0c00c000cf030ccc
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f333fc0f003cc0f0c3fc33fccff3e0fcbc3e00cfcf3
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 12405447377
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbfcc03c43f13333ccc00c00f00330fcc
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effcbc3e0cfbcf20cc8f32fcc83f2
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc33f3fbffe00cff33
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 12405447537
noncomputable def c2782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c03f033f03fc
noncomputable def c2782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83f2ffcbf3230cbc323ccbcf2
noncomputable def c2782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2782tll c2782tlr
noncomputable def c2782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3ffcfc33f3fbffe00cff33
noncomputable def c2782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2782trl c2782trr
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2782t⟩
theorem c2782tll_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tll.values = true := by
  decide +kernel
theorem c2782tlr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tlr.values = true := by
  decide +kernel
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2782tll c2782tlr (by decide +kernel) c2782tll_closed c2782tlr_closed
theorem c2782trl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782trl.values = true := by
  decide +kernel
theorem c2782trr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782trr.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2782trl c2782trr (by decide +kernel) c2782trl_closed c2782trr_closed
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 12405447577
noncomputable def c2783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c2783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0fbcf2f0c8f32fcc83f2
noncomputable def c2783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2783tll c2783tlr
noncomputable def c2783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffccfcf3ffcc0330ff8ffefffbc33
noncomputable def c2783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2783trl c2783trr
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2783t⟩
theorem c2783tll_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tll.values = true := by
  decide +kernel
theorem c2783tlr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tlr.values = true := by
  decide +kernel
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2783tll c2783tlr (by decide +kernel) c2783tll_closed c2783tlr_closed
theorem c2783trl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783trl.values = true := by
  decide +kernel
theorem c2783trr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783trr.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2783trl c2783trr (by decide +kernel) c2783trl_closed c2783trr_closed
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 14085447237
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0300cc00c303000330cc
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3cecfc8ff2ffcb3ce
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 14088671237
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3340f2c337cf10334ccdc3c403103c7c3000c3030f030cf1
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fffcecf38fce30fc00ec038ff20fcb3f2ffc83ce
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 14088679237
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdf0300f100c303030c30f1
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffce00fccff0f3b3cecfc8ff2ffc8fce
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 14088751237
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4cf2c3f7cf103f4cfdc3c703103c7c3000c3030f030cf1
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fffcecf38fcef0fcc0ef038ff20fcb3f2ffc83ce
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 14088759237
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3c40fdc3f40f1c3c7c3000c3030f030cf1
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce30ffc3f0f3b3cecfc8ff2ffc8fce
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 14155847237
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbcf100c83f203c70f100c3030f030cf1
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffce300ccff0f3b3ce00380cec338fce
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 14283847237
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbcf100cb03203c70f100c3030f030cf1
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c03c3383ceffc800e033b3ce
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 14347847237
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff200c83f2cfcb0f133c7c0c00c303003c7cf1
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc003c00cc03cf38fce033b0ce0f3bfce
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 14475847237
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f233c7cf100cbc0c03c400c00c3030c0330f1
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c03c3383ceffc800e033b3ce
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 14603847237
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbcf100c83f203c70f100c3030f030cf1
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c03c3383ce003b00e033b3ce
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 14859847237
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2f3c4032cfc80f1c3c7c0c00c3030f0c4cf1
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce30cfcce0f3b0cec0380ce333b3ce
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 14923847237
noncomputable def c2795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff200cbc320fcb0f133c7c0c00c303003c7cf1
noncomputable def c2795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce30cfc330f3b3ce00380cec338fce
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2795t⟩
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795tl.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795tr.values = true := by
  decide +kernel
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 14987847237
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbcf100c83f203c70f100c3030f030cf1
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce30cfc330f3b3ce00380cec338fce
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 15115847237
noncomputable def c2797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2c3c4cf1f3c40ccc33000c00c3030f0300f1
noncomputable def c2797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce30cf0ce0f3800e3fcbff2033b3ce
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2797t⟩
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tl.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tr.values = true := by
  decide +kernel
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 15243847237
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbcf100c83f203c70f100c3030f030cf1
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffce30cccff0f3b3ce00380cec338fce
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 15307847237
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c40320fc80f1c3c4c0c00c3030f030cf1
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cc0ffc3ff3ce3f3b0ce00380ce0f3bfce
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 14095047237
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f0300f100c303030330f1
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcfceffc83cecf3bfce
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 14101447237
noncomputable def c2801tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6c5035d5cb10e40d7572c3c5035d5cb0f14000372c000155da4710e4000372c6c50000dcb10d8800040c8a1c0001030078800040c6c500000600000000018043900000600f140000180721c00010300000d7691c
noncomputable def c2801tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1c8755769343c5155da4d1b1455769348b6235da4d10d88d76934736235da4d10e455769348a1c35da4d1b140d76934721c35da4d10e40d769343c5155d5cb1b14557572c3c5035da4d00788d76934
noncomputable def c2801tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160804521772) c2801tlll c2801tllr
noncomputable def c2801tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cd8aeab45401e2baad1510d8aeab454721cbaad151cd8806b4548b6201ad1522872eab45401e201ad151c87006b4548a1c01ad151cd8d57693401e355da4d10d8d5769348b6355da4d10d8806b454
noncomputable def c2801tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x228700035a10000000ca05c8700035a13c64baaeb622892eabad843a4baaeb61b192eabad80024baaeb60f19006bad86c6401aeb62289006bad8002401aeb61c89006bad843a401aeb61c892eabad8
noncomputable def c2801tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394627421268) c2801tlrl c2801tlrr
noncomputable def c2801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2372790610228) c2801tll c2801tlr
noncomputable def c2801trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c5155d572400055755c9439155d5725cd88d755c901e235d57250d88d755c98b6235d5725c870d755c93c5035d5725b140d755c9000035d57250d880035a17362000d6862d880035a1439035d57262870d755c9
noncomputable def c2801trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10e4006b6ba7362baada8a2d8aeab6a201e2baada89c872eab6a28a1cbaada890d8aeab6a200000194e09cd8d5755c98b6355d5724078d5755c9721d55d572628755755c9436355d57240002eab382
noncomputable def c2801trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1860884190665) c2801trll c2801trlr
noncomputable def c2801trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf16aeabb468a1abaaed190e6aeabb46000ebaaed18f16806bb466c5a01aed19c86aeabb468a1a01aed18003806bb46721a01aed18f142eab6ba6c5001adae90e42eab6ba6c50baadae90e6806bb46
noncomputable def c2801trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b16d5758af439b55d62bcf16d5758af721b55d62bdb168d758af000f55d62be286d5758af439a35d62bdc868d758af8a1a35d62be28680038af000e000e25dc8680038af000e35d62bcf168d758af
noncomputable def c2801trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861514607430) c2801trrl c2801trrr
noncomputable def c2801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036161300154) c2801trl c2801trr
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346486177) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba8d755d5601ac0018000), (unpackWindows 16 3 5 0x8b62e6c50d880f18a1ce439b169e2d439b1435c86b6283c5087200038000), c2801t⟩
theorem c2801tlll_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tlll.values = true := by
  decide +kernel
theorem c2801tllr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tllr.values = true := by
  decide +kernel
theorem c2801tll_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160804521772) c2801tlll c2801tllr (by decide +kernel) c2801tlll_closed c2801tllr_closed
theorem c2801tlrl_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tlrl.values = true := by
  decide +kernel
theorem c2801tlrr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tlrr.values = true := by
  decide +kernel
theorem c2801tlr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394627421268) c2801tlrl c2801tlrr (by decide +kernel) c2801tlrl_closed c2801tlrr_closed
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2372790610228) c2801tll c2801tlr (by decide +kernel) c2801tll_closed c2801tlr_closed
theorem c2801trll_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801trll.values = true := by
  decide +kernel
theorem c2801trlr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801trlr.values = true := by
  decide +kernel
theorem c2801trl_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1860884190665) c2801trll c2801trlr (by decide +kernel) c2801trll_closed c2801trlr_closed
theorem c2801trrl_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801trrl.values = true := by
  decide +kernel
theorem c2801trrr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801trrr.values = true := by
  decide +kernel
theorem c2801trr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861514607430) c2801trrl c2801trrr (by decide +kernel) c2801trrl_closed c2801trrr_closed
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036161300154) c2801trl c2801trr (by decide +kernel) c2801trl_closed c2801trr_closed
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346486177) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 14104671237
noncomputable def c2802tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c2802tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c2802tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c2802tlll c2802tllr
noncomputable def c2802tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4c31f0c73ccc333ccc0f33fcc
noncomputable def c2802tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f13cc7f3103c4cf1
noncomputable def c2802tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c2802tlrl c2802tlrr
noncomputable def c2802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2802tll c2802tlr
noncomputable def c2802trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0dffc430dcc37f0d
noncomputable def c2802trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c2802trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2802trll c2802trlr
noncomputable def c2802trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf38ccecc380cec33bcce
noncomputable def c2802trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2802trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2802trrl c2802trrr
noncomputable def c2802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2802trl c2802trr
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2802t⟩
theorem c2802tlll_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlll.values = true := by
  decide +kernel
theorem c2802tllr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tllr.values = true := by
  decide +kernel
theorem c2802tll_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c2802tlll c2802tllr (by decide +kernel) c2802tlll_closed c2802tllr_closed
theorem c2802tlrl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlrl.values = true := by
  decide +kernel
theorem c2802tlrr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlrr.values = true := by
  decide +kernel
theorem c2802tlr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c2802tlrl c2802tlrr (by decide +kernel) c2802tlrl_closed c2802tlrr_closed
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2802tll c2802tlr (by decide +kernel) c2802tll_closed c2802tlr_closed
theorem c2802trll_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trll.values = true := by
  decide +kernel
theorem c2802trlr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trlr.values = true := by
  decide +kernel
theorem c2802trl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2802trll c2802trlr (by decide +kernel) c2802trll_closed c2802trlr_closed
theorem c2802trrl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trrl.values = true := by
  decide +kernel
theorem c2802trrr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trrr.values = true := by
  decide +kernel
theorem c2802trr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2802trrl c2802trrr (by decide +kernel) c2802trrl_closed c2802trrr_closed
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2802trl c2802trr (by decide +kernel) c2802trl_closed c2802trr_closed
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 14104751237
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf7f0f103cf43f3dfc03000f1000c3c0303c030f0f1
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff3ce0c3fcf0fffcfc833ce00fc833f23cfc8f3ce
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 14171847237
noncomputable def c2804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc333f0c033030cc033c0ccc333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c2804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32c0c8c32ffc73f13fc4032f3c70f133c7fcc0f333cc03c43f1
noncomputable def c2804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2804tll c2804tlr
noncomputable def c2804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ecc38f0ef03b00e303830effcb3f23fcbf32ccc8f320fc800e
noncomputable def c2804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfffff0fcc33f0ccfffc0fc033c0ffcecf38fce300ccc3
noncomputable def c2804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2804trl c2804trr
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2804t⟩
theorem c2804tll_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tll.values = true := by
  decide +kernel
theorem c2804tlr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tlr.values = true := by
  decide +kernel
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2804tll c2804tlr (by decide +kernel) c2804tll_closed c2804tlr_closed
theorem c2804trl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804trl.values = true := by
  decide +kernel
theorem c2804trr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804trr.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2804trl c2804trr (by decide +kernel) c2804trl_closed c2804trr_closed
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 14299847237
noncomputable def c2805tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c0fc00f30c3cc3cf30030c30c30000c30030f00c3cc30
noncomputable def c2805tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c0cf3030f00cfc0300c0c00033000c03fc30ff0f3fc3c00c
noncomputable def c2805tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c2805tllll c2805tlllr
noncomputable def c2805tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ccfc33000ccc0333c0ccf3c30ff0cff0300f0cc3c33ff0c
noncomputable def c2805tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccc3f33c3cc3cf33f3ccff33003ccc3333cccc3f33303cc
noncomputable def c2805tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c2805tllrl c2805tllrr
noncomputable def c2805tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c2805tlll c2805tllr
noncomputable def c2805tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf1333c4f0f1fc3c40cf1c03c4c0f13ff33ffcc003c7c0f1
noncomputable def c2805tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032300c8fff1fffc40032c3fc4cff13f3c7fcf103fc7cff1
noncomputable def c2805tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c2805tlrll c2805tlrlr
noncomputable def c2805tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c323f0c8cc32f30c83c32fc0c80c320c0cb30323c0cb0c32
noncomputable def c2805tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc83f32cfcc8ff32fccc8cf320cccb33323cccbcf32
noncomputable def c2805tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c2805tlrrl c2805tlrrr
noncomputable def c2805tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2805tlrl c2805tlrr
noncomputable def c2805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c2805tll c2805tlr
noncomputable def c2805trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff2f3fcbf3f203fcb0ff20cfcb33f2c0fc8c3f2f0fc8f3f2
noncomputable def c2805trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00efc03bc00e0c03b300e0003b000ecffc8fff2fffc8c00e
noncomputable def c2805trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2805trlll c2805trllr
noncomputable def c2805trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0ef3c3bfc0e03c3b0f0e0f03b3c0ec3038cc0ef3038fc0e
noncomputable def c2805trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3bccce30f3bc3ce3033bc0cecfc38ff0effc38ccce
noncomputable def c2805trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2805trlrl c2805trlrr
noncomputable def c2805trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c2805trll c2805trlr
noncomputable def c2805trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330033c00cffcefff383003f3f383fce3cf3bf3ce33f3b3fce
noncomputable def c2805trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c33f30cff03ffc0cf0c3ff00c3f030f00f3c033f00f3f03
noncomputable def c2805trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2805trrll c2805trrlr
noncomputable def c2805trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ff0f3fc30ffcc3fcf0ffcff0cffc3ccf0cf3c3fcf0fffc3
noncomputable def c2805trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc3fffcfffcffffccffcf3ff3f3fffcff0cffff3ff
noncomputable def c2805trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212223) c2805trrrl c2805trrrr
noncomputable def c2805trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261315) c2805trrl c2805trrr
noncomputable def c2805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2805trl c2805trr
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2805t⟩
theorem c2805tllll_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tllll.values = true := by
  decide +kernel
theorem c2805tlllr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlllr.values = true := by
  decide +kernel
theorem c2805tlll_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c2805tllll c2805tlllr (by decide +kernel) c2805tllll_closed c2805tlllr_closed
theorem c2805tllrl_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tllrl.values = true := by
  decide +kernel
theorem c2805tllrr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tllrr.values = true := by
  decide +kernel
theorem c2805tllr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c2805tllrl c2805tllrr (by decide +kernel) c2805tllrl_closed c2805tllrr_closed
theorem c2805tll_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c2805tlll c2805tllr (by decide +kernel) c2805tlll_closed c2805tllr_closed
theorem c2805tlrll_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlrll.values = true := by
  decide +kernel
theorem c2805tlrlr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlrlr.values = true := by
  decide +kernel
theorem c2805tlrl_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c2805tlrll c2805tlrlr (by decide +kernel) c2805tlrll_closed c2805tlrlr_closed
theorem c2805tlrrl_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlrrl.values = true := by
  decide +kernel
theorem c2805tlrrr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlrrr.values = true := by
  decide +kernel
theorem c2805tlrr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c2805tlrrl c2805tlrrr (by decide +kernel) c2805tlrrl_closed c2805tlrrr_closed
theorem c2805tlr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2805tlrl c2805tlrr (by decide +kernel) c2805tlrl_closed c2805tlrr_closed
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c2805tll c2805tlr (by decide +kernel) c2805tll_closed c2805tlr_closed
theorem c2805trlll_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trlll.values = true := by
  decide +kernel
theorem c2805trllr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trllr.values = true := by
  decide +kernel
theorem c2805trll_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2805trlll c2805trllr (by decide +kernel) c2805trlll_closed c2805trllr_closed
theorem c2805trlrl_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trlrl.values = true := by
  decide +kernel
theorem c2805trlrr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trlrr.values = true := by
  decide +kernel
theorem c2805trlr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2805trlrl c2805trlrr (by decide +kernel) c2805trlrl_closed c2805trlrr_closed
theorem c2805trl_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c2805trll c2805trlr (by decide +kernel) c2805trll_closed c2805trlr_closed
theorem c2805trrll_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trrll.values = true := by
  decide +kernel
theorem c2805trrlr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trrlr.values = true := by
  decide +kernel
theorem c2805trrl_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2805trrll c2805trrlr (by decide +kernel) c2805trrll_closed c2805trrlr_closed
theorem c2805trrrl_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trrrl.values = true := by
  decide +kernel
theorem c2805trrrr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trrrr.values = true := by
  decide +kernel
theorem c2805trrr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212223) c2805trrrl c2805trrrr (by decide +kernel) c2805trrrl_closed c2805trrrr_closed
theorem c2805trr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261315) c2805trrl c2805trrr (by decide +kernel) c2805trrl_closed c2805trrr_closed
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2805trl c2805trr (by decide +kernel) c2805trl_closed c2805trr_closed
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 2) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 14363847237
noncomputable def c2806tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f000fc303f033cc00f30c3cc3cf30330c00c30c30c0c030000c30030f00c3cc30
noncomputable def c2806tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0c030330c0c3c030300ccc033f00c30030000cc0030cff003fc30ff0f3fc3c00c
noncomputable def c2806tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c2806tllll c2806tlllr
noncomputable def c2806tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cc0033300cc3fc303f0ccfc33ff0c33c300f0cc3c30fc0c0f0333c0cff033cf0c
noncomputable def c2806tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cc00f3303cc3f3303ccccf333fccc333300cccc3330f0cc0c33330ccfc333cccc
noncomputable def c2806tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c2806tllrl c2806tllrr
noncomputable def c2806tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248844) c2806tlll c2806tllr
noncomputable def c2806tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f1003c700f13ff303fcccff33ffcc33f300fccc3f30f3cc0cf3333ccfcf33cfcc
noncomputable def c2806tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff103fc70ff13f3c43cf1cf3c7fcf1333c40cf1c33c4f0f10c3c730f1fc3c7ccf1
noncomputable def c2806tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c2806tlrll c2806tlrlr
noncomputable def c2806tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc32030cb0c323c0c83032cc0cbf032300c80032c00c8fff10ffc73ff1fffc7c032
noncomputable def c2806tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f23fcc83f32cfccbff3233cc80f32c3cc8fc320f0cb3c32ff0cbcf32
noncomputable def c2806tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c2806tlrrl c2806tlrrr
noncomputable def c2806tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2806tlrl c2806tlrr
noncomputable def c2806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2806tll c2806tlr
noncomputable def c2806trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000efffc8000ecffcbcff20ffc8fff2c3fcbf3f203fcb33f2f0fc833f23cfc8cff2
noncomputable def c2806trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0eff0380f0ecf03bcc0e0f038fc0ec303bf00e0303b300ef0038300e3c038cc0e
noncomputable def c2806trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2806trlll c2806trllr
noncomputable def c2806trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fcefcf380fceccf3bc3ce0cf38f3cec0f3bff0e00f3b3f0ef3c383f0e3fc38c3ce
noncomputable def c2806trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00c0c03cc00fc0030c00cf003c000fffce0000f3fcef3f383fce3ff38c003
noncomputable def c2806trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c2806trlrl c2806trlrr
noncomputable def c2806trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c2806trll c2806trlr
noncomputable def c2806trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33fc0fff030fc0ccf03f3c0f3f0303c0cfc03ff00c3c033300fcc03cf00f0f03
noncomputable def c2806trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3ff0fffc30ff0ccfc3f3f0f3fc303f0cf3c3fcf0c33c330f0fc3c3ccf0f0fc3
noncomputable def c2806trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197571) c2806trrll c2806trrlr
noncomputable def c2806trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f3fffcff0f3fcccfff33ff3cff033fcf0fffc3fc30ff303ffc0ffcc3ff0cff
noncomputable def c2806trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0fffccffff3fff3fff03ffcf3fffcffc33ff30fffc3ffccfff0fff
noncomputable def c2806trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197631) c2806trrrl c2806trrrr
noncomputable def c2806trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c2806trrl c2806trrr
noncomputable def c2806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199683) c2806trl c2806trr
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2806t⟩
theorem c2806tllll_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tllll.values = true := by
  decide +kernel
theorem c2806tlllr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlllr.values = true := by
  decide +kernel
theorem c2806tlll_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c2806tllll c2806tlllr (by decide +kernel) c2806tllll_closed c2806tlllr_closed
theorem c2806tllrl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tllrl.values = true := by
  decide +kernel
theorem c2806tllrr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tllrr.values = true := by
  decide +kernel
theorem c2806tllr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c2806tllrl c2806tllrr (by decide +kernel) c2806tllrl_closed c2806tllrr_closed
theorem c2806tll_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248844) c2806tlll c2806tllr (by decide +kernel) c2806tlll_closed c2806tllr_closed
theorem c2806tlrll_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlrll.values = true := by
  decide +kernel
theorem c2806tlrlr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlrlr.values = true := by
  decide +kernel
theorem c2806tlrl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c2806tlrll c2806tlrlr (by decide +kernel) c2806tlrll_closed c2806tlrlr_closed
theorem c2806tlrrl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlrrl.values = true := by
  decide +kernel
theorem c2806tlrrr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlrrr.values = true := by
  decide +kernel
theorem c2806tlrr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c2806tlrrl c2806tlrrr (by decide +kernel) c2806tlrrl_closed c2806tlrrr_closed
theorem c2806tlr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2806tlrl c2806tlrr (by decide +kernel) c2806tlrl_closed c2806tlrr_closed
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2806tll c2806tlr (by decide +kernel) c2806tll_closed c2806tlr_closed
theorem c2806trlll_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trlll.values = true := by
  decide +kernel
theorem c2806trllr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trllr.values = true := by
  decide +kernel
theorem c2806trll_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2806trlll c2806trllr (by decide +kernel) c2806trlll_closed c2806trllr_closed
theorem c2806trlrl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trlrl.values = true := by
  decide +kernel
theorem c2806trlrr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trlrr.values = true := by
  decide +kernel
theorem c2806trlr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c2806trlrl c2806trlrr (by decide +kernel) c2806trlrl_closed c2806trlrr_closed
theorem c2806trl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c2806trll c2806trlr (by decide +kernel) c2806trll_closed c2806trlr_closed
theorem c2806trrll_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trrll.values = true := by
  decide +kernel
theorem c2806trrlr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trrlr.values = true := by
  decide +kernel
theorem c2806trrl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197571) c2806trrll c2806trrlr (by decide +kernel) c2806trrll_closed c2806trrlr_closed
theorem c2806trrrl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trrrl.values = true := by
  decide +kernel
theorem c2806trrrr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trrrr.values = true := by
  decide +kernel
theorem c2806trrr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197631) c2806trrrl c2806trrrr (by decide +kernel) c2806trrrl_closed c2806trrrr_closed
theorem c2806trr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c2806trrl c2806trrr (by decide +kernel) c2806trrl_closed c2806trrr_closed
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199683) c2806trl c2806trr (by decide +kernel) c2806trl_closed c2806trr_closed
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 14491847237
noncomputable def c2807tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c2807tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c8ff10fc73f1ffc4cf103c70f1cf330ccf3303ccff33cf1
noncomputable def c2807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2807tll c2807tlr
noncomputable def c2807trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3b30e3c3bc0ec038c0e0c3bff2cfc8ff2fcc8332ccc8f320fc800e
noncomputable def c2807trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfffff0fcc33f0ccfffc0fc033c0ffcecf38fce300ccc3
noncomputable def c2807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2807trl c2807trr
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2807t⟩
theorem c2807tll_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tll.values = true := by
  decide +kernel
theorem c2807tlr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tlr.values = true := by
  decide +kernel
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2807tll c2807tlr (by decide +kernel) c2807tll_closed c2807tlr_closed
theorem c2807trl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807trl.values = true := by
  decide +kernel
theorem c2807trr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807trr.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2807trl c2807trr (by decide +kernel) c2807trl_closed c2807trr_closed
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
