import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1925M : Machine 4 := unpackMachine4 11276645297
noncomputable def c1925tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x555403de78005500f79e02d5403de780aac00f79c00000000060000069a9180000003ddc52aac00f79c0
noncomputable def c1925tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a7bceaa40003523281000a7bceaa6b551fb79e001547ede780b551fb79e055547ede7800000003281
noncomputable def c1925tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977755527648) c1925tlll c1925tllr
noncomputable def c1925tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e095551ef3ae1ad547bceb840551ef3ae1556bdbceaa6b5af6f3aa92d547bceb86aaaf6f3aa9016bdbceaa4aaaf6f3aa9ad6a7bceaa6aaa9ef3aa92d6a7bceaa555a9ef3aa9000bdbceaa4b5af6f3aa9
noncomputable def c1925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732995467945) c1925tll c1925tlr
noncomputable def c1925trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d6a7edd53ab5a80f754e016a7edd538b5a80f754e2aaa03dd53aaaa80f754e556a03dd53800000fa6ba01547d37098aac00fa836562000020795880000382000a0001438002e9a950eaab0000207805a80f754e
noncomputable def c1925trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c001f57caac00fdbc3aab003f6f0caac0007bc3000a001eead5880007bc3aab0001ef0eaac0007876ad5403f71795880007eeaad54001f17ab5a9fb754e2d54001f1795550007c5e2d5403f71780001f4d483
noncomputable def c1925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1467435677006) c1925trl c1925trr
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3369401844610) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1fa03e8fdb80f73e9ba6a40038000), (unpackWindows 15 3 5 0x15560aac56b5556a5ad6aaa9555016aac42b552aaa2d5402a80028000), c1925t⟩
theorem c1925tlll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlll.values = true := by
  decide +kernel
theorem c1925tllr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tllr.values = true := by
  decide +kernel
theorem c1925tll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977755527648) c1925tlll c1925tllr (by decide +kernel) c1925tlll_closed c1925tllr_closed
theorem c1925tlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlr.values = true := by
  decide +kernel
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732995467945) c1925tll c1925tlr (by decide +kernel) c1925tll_closed c1925tlr_closed
theorem c1925trl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trl.values = true := by
  decide +kernel
theorem c1925trr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trr.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1467435677006) c1925trl c1925trr (by decide +kernel) c1925trl_closed c1925trr_closed
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3369401844610) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 17676645297
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff3038cf303c40300f33032
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 18956645297
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c73cc03c4ccc00c00ccc3303cc
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30fccf33038c33f0cc03f
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 21516645297
noncomputable def c1928tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3003ccc0f30c3f0000c003f0c0fc3c3f0
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc7cff10ffc70ff1003c700f103fc4cff1
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c1928tll c1928tlr
noncomputable def c1928trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38c0cef033b000efffc40032300c8300e
noncomputable def c1928trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff30f3003ff00f33cf3bf3ce003cc30f3
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1928t⟩
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tll.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlr.values = true := by
  decide +kernel
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trl.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trr.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 24076645297
noncomputable def c1929tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd48ca0715500f79e0562003de7c00000003281015403de780b5500f79e0000000006000006da9180000003ddc52b5500f79e0
noncomputable def c1929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x87200000e0aaac1ef3ac101540000e095880000382c56a7bceaa558a9ef3aa9016a7bceaa4b5a9ef3aa9ad6a7bceaa4aac1ef3ac1
noncomputable def c1929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543977) c1929tll c1929tlr
noncomputable def c1929trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc56a03dd53805a80f754e2d6a03dd53ab5a80f754e01547db7098aac00fb836000bb6a543aaac000081ec438000207800000fb6ba
noncomputable def c1929trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c001f77caac0007bc3aab0001ef0f10e0007bc35620001f9b80001f6d4832d54001f17ab550007c5ec554001f1780028007bab
noncomputable def c1929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480288335182) c1929trl c1929trr
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f73edbb6a40038000), (unpackWindows 15 3 5 0x18872aac1558562b8ad6b5a96b5016aac4315556aa2d5402a80028000), c1929t⟩
theorem c1929tll_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tll.values = true := by
  decide +kernel
theorem c1929tlr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tlr.values = true := by
  decide +kernel
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543977) c1929tll c1929tlr (by decide +kernel) c1929tll_closed c1929tlr_closed
theorem c1929trl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929trl.values = true := by
  decide +kernel
theorem c1929trr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929trr.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480288335182) c1929trl c1929trr (by decide +kernel) c1929trl_closed c1929trr_closed
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 25356645297
noncomputable def c1930tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001958ca0673400f58d82a2c03d63a268b00f58e8015003d6360b3400f58d8000000006000001f2b180000003d585113400f58d8
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27341eb19d901500000e080541eb19d92cd07ac67651341eb19d92ce67ac66851399eb19a101667ac6684a899eb19a19a267ac66867399eb19a1
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703273377) c1930tll c1930tlr
noncomputable def c1930trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3980f544644e603d511805980f54462a2603d511a68980f54469a2c0001c7916d000071eb69c0000e08002800040e000a7cad03805400f9b2e
noncomputable def c1930trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18001f35ca8b0007abb9a2c001eaed16d0007abb2a2c001f5980028007aa32cd0001ed591340007b569cd0001ed5800000f95b3
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695495636038) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1195879957378) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf901ea7cac0038000), (unpackWindows 15 3 5 0x8b6a68b15169ce689ccb39cd132a2602ce73422682cd002a00028000), c1930t⟩
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tll.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tlr.values = true := by
  decide +kernel
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703273377) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trl.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trr.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695495636038) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1195879957378) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 1036645337
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3cfc8c0e3c3b032ccc83cc00c033003c70f2
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 2316645357
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30f3ccf23fc8c0e0cc40f100c00cc0f33032
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 4876645357
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f31f3cc43f31c3cc7c3cc03cc4cf31c0f33c3f000f3303f0000c003f030fc0c3cc
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c833f2fffc73ff13ffc40032f3fc70ff133fc700f1ffcc400f103fc43ff1
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3833cec0f3bc0ce00f38c3cec0338300e00338000e3cfcbf3f2c0038c0ce
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf0ff3ccfcff3f3f3fcf03f3c30f3cc3cc00f33cf3bf3cec03cf0fcf
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 8716645357
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf33fccc0ecfc8ff23c3b0f2c0cb3320cc40300cc03cc03c4cf2
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 9996645357
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff23038cf303c703200c03cc0cc4cf2
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 11276645357
noncomputable def c1936tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa7cd6ea40001d2328100007cb8a06f7537b9ae82dd4dee6ba257537b9ae80000000ca0752900f9ae895d403e6ba2f7500f9ae8015403e6ba00000000180000103a460000000f97142dd403e6ba005537b9ae8
noncomputable def c1936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x65b038256a40000e0a5a9000038256a47cd6f2657bf735ba9bdefdcd6ea40550000382d4afdcd6ea4002f735ba9016fdcd6ea657b9f35ba9d4ae7cd6ea4b7b9f35ba9bdee7cd6ea4b7bf735ba9
noncomputable def c1936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24594570153) c1936tll c1936tlr
noncomputable def c1936trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x95eedee555805bb7b95562deedee555a57b80f9556d4ae03e5558b7b80f9556bdee03e55595a91f2dec256a403e64d800280f96ba2ab596c2478002c0e950ebab4000247a52d000091e0154d81f49805b80f9556
noncomputable def c1936trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ead65bdccb94b4001f32caad65bdccb2ab4001f32c0001f2d817000a001f2aeead0007ccbbab47cb65d8b7565bdd66bdd596f759af750007d662dd4001f59a5750007d66d4a4001f5980003607483
noncomputable def c1936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263025616214) c1936trl c1936trr
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65bd6f7203e72d81f2d81d2d81c0038000), (unpackWindows 16 3 5 0x94b57568aad5ef795ee5bdf52b80b756a5a94af754aea2dd402a80028000), c1936t⟩
theorem c1936tll_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tll.values = true := by
  decide +kernel
theorem c1936tlr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tlr.values = true := by
  decide +kernel
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24594570153) c1936tll c1936tlr (by decide +kernel) c1936tll_closed c1936tlr_closed
theorem c1936trl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trl.values = true := by
  decide +kernel
theorem c1936trr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trr.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263025616214) c1936trl c1936trr (by decide +kernel) c1936trl_closed c1936trr_closed
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 17676645357
noncomputable def c1937tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31f3cc40f3130f33c3ccc3cc7c3f000f3303f0000c003f030fc303cc
noncomputable def c1937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff133fc7cff10ffc700f103fc7ff31cfcc4ff31003c70ff1
noncomputable def c1937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1937tll c1937tlr
noncomputable def c1937trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ce3cf3bc0ce0c038c0ce0cf38f3f2fcfc833f2000c8c032ccfcb000e
noncomputable def c1937trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffc0fffc3ffc30f3003cf00f3cc3cccfff
noncomputable def c1937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1937trl c1937trr
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1937t⟩
theorem c1937tll_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tll.values = true := by
  decide +kernel
theorem c1937tlr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tlr.values = true := by
  decide +kernel
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1937tll c1937tlr (by decide +kernel) c1937tll_closed c1937tlr_closed
theorem c1937trl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trl.values = true := by
  decide +kernel
theorem c1937trr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trr.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1937trl c1937trr (by decide +kernel) c1937trl_closed c1937trr_closed
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 21516645357
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x86200000e08054000038246200000e091aa9ef3aa1ad6a7bcea8755a9ef3aa12a347bceb040002de328146a003de7800000003281ad5003de7800000000180000175bc60000000f7614d55003de7800001eec281
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd430001ef0c0028007ba3aa30001ef0d1a80007c5ead50001f17b5540007c5e00007bade5f55a80f744e01507baf4fab5a80f744e2a3403de0b8002dd6f40eaa30000207b50c000081e000a03dd6c91aa80f744e
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf7bade7bac0038000), (unpackWindows 12 3 5 0x2a35a862a8c2355d56b5ad51a86aa8ad5002a00028000), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 22796645357
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2188000038201500000e0918800003822eaa7bcea86b5a9ef3aa1d56a7bcea8405d1ef3ac100007bb0a04ba800f79e00000000ca06b5400f79e00000000060000000f7614d55003de7800005d6f281
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x350c0007bc3000a001ee8ea8c0007bc32ea0001f17ab540007c5ed550001f1780001eeb797d56a03dd1380029eebd3ead6a03dd13805d00f782eaa30000207b50c000081e000a03dd6c8baa80f744e
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bac0038000), (unpackWindows 11 3 5 0x2eb50c55182eabaad6b5a9750d5515aa00028000), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 24076645357
noncomputable def c1940tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d2328100007cb8a0797500f9ae8972403e6ba00000003281015403e6ba0b7500f9ae80000000060000044e9180000003e5c52f7500f9ae8
noncomputable def c1940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x65b1382000a0001438055000038256a40000e0a5a90000382e5ee7cd6ea65cb9f35ba9016e7cd6ea4b7b9f35ba9bdee7cd6ea752e1f35bc9
noncomputable def c1940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703814569) c1940tll c1940tlr
noncomputable def c1940trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7b80f9556e5ee03e55595a91f2de46016e03e5558b7b80f95560154d89f49b52e00f9936bab4000247b92d000091e2ab596c647800280f96ba
noncomputable def c1940trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe4b4001f32c0028007cab2ab4001f32eead0007ccb9724001f59800036274832dd4001f59af750007d66e5d4001f5980001f2d897
noncomputable def c1940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2597248275798) c1940trl c1940trr
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 743347470) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3e72d89f2d89d2d89c0038000), (unpackWindows 17 3 5 0x6a5ce4b57568aad4b97e5ef7bdcb7b80b79724ad4b9755eea2dd402a80028000), c1940t⟩
theorem c1940tll_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tll.values = true := by
  decide +kernel
theorem c1940tlr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tlr.values = true := by
  decide +kernel
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703814569) c1940tll c1940tlr (by decide +kernel) c1940tll_closed c1940tlr_closed
theorem c1940trl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940trl.values = true := by
  decide +kernel
theorem c1940trr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940trr.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2597248275798) c1940trl c1940trr (by decide +kernel) c1940trl_closed c1940trr_closed
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 743347470) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 25356645357
noncomputable def c1941tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x452328100007cb8a0797500f9ae8d72403e6ba00000003281015403e6ba0b7500f9ae8000000006000003629180000003e5c52f7500f9ae8
noncomputable def c1941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001438055000038256a40000e0a5a90000382e5ee7cd6ea75cb9f35ba9016e7cd6ea4b7b9f35ba9bdee7cd6ea55ae1f35bc9
noncomputable def c1941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703814569) c1941tll c1941tlr
noncomputable def c1941trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe5ee03e555805b80f95562dee03e555af7b80f955656b803e64d800280f96babab4000247b92d000091e015596c7498aad1f2de46
noncomputable def c1941trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe4b4001f32c0028007cab2ab4001f32eead0007ccbd724001f59800065b14832dd4001f59af750007d66e5d4001f5980001f2d897
noncomputable def c1941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3696759903574) c1941trl c1941trr
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727880974) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7ce5b13e5ad8a40038000), (unpackWindows 16 3 5 0x56b9c96aead155ad72fcbdef7b96f7016fae4b9755eea2dd402a80028000), c1941t⟩
theorem c1941tll_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tll.values = true := by
  decide +kernel
theorem c1941tlr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tlr.values = true := by
  decide +kernel
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703814569) c1941tll c1941tlr (by decide +kernel) c1941tll_closed c1941tlr_closed
theorem c1941trl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trl.values = true := by
  decide +kernel
theorem c1941trr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trr.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3696759903574) c1941trl c1941trr (by decide +kernel) c1941trl_closed c1941trr_closed
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727880974) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 1036645377
noncomputable def c1942tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29ef3aa90000000ca040001d23281ad5576de7800555db79e02d5576de7831555db79e0c55403de780b5500f79e0ad5403de78000000f77140000000060000038e9180015403de78158800f79e0
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2188000038201540000e0958800003822ab07bceb0715ab6f3aa9562adbceaa6aac1ef3ac12d6adbceaa4002b6f3aa9016adbceaa715a9ef3aa92d6a7bceaa6b5a9ef3aa9562a7bceaa6b5ab6f3aa9
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24325864105) c1942tll c1942tlr
noncomputable def c1942trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5addb754e562a03dd53805addb754ead6a03dd53805a80f754e2d6a03dd53b15a80f754eaab003de0d8aac1eee81e0155771f09aaac000081e000a0001438002b8e950ec430000207958800f76ba
noncomputable def c1942trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab07bb6f0eaac1eedbc3aab0001ef0c0028007bab2ab0001ef0f10c0007bc3ad547bb71795880007c5e2d547bb717ab550007c5ec56b76dd538b550007c5ec554001f1780005dc7483
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979329176910) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32433026) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb6e03dcf771eed71d3771c0038000), (unpackWindows 15 3 5 0x18862aac1558562b8ad6b5a96b5016aac4315556aa2d5402a80028000), c1942t⟩
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tll.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlr.values = true := by
  decide +kernel
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24325864105) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trl.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trr.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979329176910) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32433026) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 1036653397
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032300c800f100fc40fcd0ffc003cc000c00cf00cfc00fcc
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc0f33303cc30f333c3830cec3fc8c00e0c0383cce
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 1036669397
noncomputable def c1944tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000e48ca06f7500f9ae8d5d403e6ba15a900f9ae8000b96e6aa010500f9ae80000000060000065c9180000003e5c5217500f9ae8
noncomputable def c1944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15a9000038296a40000e0a0ad1f35bc9bab47cd6f240550000382bdee7cd6ea757b9f35ba900207cd6ea410b9f35ba985ee7cd6ea55ab9f35ba9
noncomputable def c1944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57890837) c1944tll c1944tlr
noncomputable def c1944trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x357b80f955656ae03e555810b80f955685ee03e555af7b80f955601547cbb49a0ad00f9936000b972543aead000091ed4b40002478aad00f96ba
noncomputable def c1944trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x352d0007ccb01547cb73ac0028007cab82b4001f32eead0007ccb56a4001f5981051f2dd6685d4001f59af750007d66d5d4001f5980001f2e483
noncomputable def c1944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254148950) c1944trl c1944trr
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e407c9f2e3e5b97240038000), (unpackWindows 17 3 5 0x6a5abab505695abeaf7bdef0bdc10bab520021abaaf7542ea041402a80028000), c1944t⟩
theorem c1944tll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tll.values = true := by
  decide +kernel
theorem c1944tlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlr.values = true := by
  decide +kernel
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57890837) c1944tll c1944tlr (by decide +kernel) c1944tll_closed c1944tlr_closed
theorem c1944trl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trl.values = true := by
  decide +kernel
theorem c1944trr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trr.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254148950) c1944trl c1944trr (by decide +kernel) c1944trl_closed c1944trr_closed
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 1036693397
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cb03f203f340cf100fc7003203f303ff000f300cf0000c00f300cfc000f1
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff30ffccc0f30f3380f330c3cccf0e0fc38c00ec3fc8cff20c03830ce
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 1036709397
noncomputable def c1946tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339500fbbf0e65403eefc394500fbbf02e5403eefc299500fbbf0000003edc50002edbbba80000000060000040e91800001b72460005500fbbf0
noncomputable def c1946tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3777815000a7ddf2a400000032810000748ca040003923281a65579eefc33955e7bbf0015579eefc39455e7bbf02e5579eefc39955e7bbf0
noncomputable def c1946tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497334004720) c1946tlll c1946tllr
noncomputable def c1946tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ccf77ca9e5333ddf2a55cc9f77ca9000b3ddf2a55ca4f77ca9a6727ddf2a739c9f77ca901727ddf2a794c9f77ca92e727ddf2a799c9f77ca9
noncomputable def c1946tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa7280000e0b2ae1f77cd101540000e095ca000038257333ddf2a4aae1f77cd1a6733ddf2a739ccf77ca9e6733ddf2a68ae1f77cd1
noncomputable def c1946tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798007721129) c1946tlrl c1946tlrr
noncomputable def c1946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497365970089) c1946tll c1946tlr
noncomputable def c1946trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaae00fb6ba5728ddde7080555e07e2601547dbb89a8ae00fba36cab8000287b94e0000a1e000a0001438002c0e950e000bb725438aae6ef0a1e
noncomputable def c1946trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x394cde7b55e2e7379ed5795cc80fb55e5729b6ed57805cde7b55ea67203ed57b39c80fb55e017203ed57b94c80fb55e2e7203ed57b99c80fb55e
noncomputable def c1946trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482739767886) c1946trll c1946trlr
noncomputable def c1946trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29956ef3e6ece55bbcf9b95ca0007e6ee5147db79b8b956ef3e6ea654001f9bb3950007e6ece7379ed57b99cde7b55e2e54001f9bb9950007e6e
noncomputable def c1946trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1547db77ccaae6ef3dd3a2b9bbcf74f2ae6ef3dd3a2b8001f74f2ae0007dd300007db920c0028007dab2ab8001f74f94e0007dd3
noncomputable def c1946trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98595971) c1946trrl c1946trrr
noncomputable def c1946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2859607766366) c1946trl c1946trr
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116327298) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e7bdb7603edbbbeef3dde07db8fb6edc981d3781c0038000), (unpackWindows 20 3 5 0xe53995728ae155c5733cce739cd3392e73ca6405cab94e6559caa995172ae51402a80028000), c1946t⟩
theorem c1946tlll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlll.values = true := by
  decide +kernel
theorem c1946tllr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tllr.values = true := by
  decide +kernel
theorem c1946tll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497334004720) c1946tlll c1946tllr (by decide +kernel) c1946tlll_closed c1946tllr_closed
theorem c1946tlrl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlrl.values = true := by
  decide +kernel
theorem c1946tlrr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlrr.values = true := by
  decide +kernel
theorem c1946tlr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798007721129) c1946tlrl c1946tlrr (by decide +kernel) c1946tlrl_closed c1946tlrr_closed
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497365970089) c1946tll c1946tlr (by decide +kernel) c1946tll_closed c1946tlr_closed
theorem c1946trll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trll.values = true := by
  decide +kernel
theorem c1946trlr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trlr.values = true := by
  decide +kernel
theorem c1946trl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482739767886) c1946trll c1946trlr (by decide +kernel) c1946trll_closed c1946trlr_closed
theorem c1946trrl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trrl.values = true := by
  decide +kernel
theorem c1946trrr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trrr.values = true := by
  decide +kernel
theorem c1946trr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98595971) c1946trrl c1946trrr (by decide +kernel) c1946trrl_closed c1946trrr_closed
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2859607766366) c1946trl c1946trr (by decide +kernel) c1946trl_closed c1946trr_closed
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116327298) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 1036717397
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c803f103f3700320ffc003cc000c00cf00cfc000f1
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc0f33303cc30f333c3830cec3fc8c00e0c0383cce
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 1036749397
noncomputable def c1948tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000e48ca06f7500f9ae8d5d403e6ba15a900f9ae8000b96e6aa011500f9ae80000000060000065c9180000003e5c5237500f9ae8
noncomputable def c1948tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15a9000038296a40000e0a2ad1f35bc9bab47cd6f240550000382bdee7cd6ea757b9f35ba900227cd6ea411b9f35ba98dee7cd6ea55ab9f35ba9
noncomputable def c1948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57890965) c1948tll c1948tlr
noncomputable def c1948trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x357b80f955656ae03e555811b80f95568dee03e555af7b80f955601547cbb49a2ad00f9936000b972543aead000091ed4b40002478aad00f96ba
noncomputable def c1948trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x352d0007ccb01547cb73ac0028007cab8ab4001f32eead0007ccb56a4001f5981151f2dd668dd4001f59af750007d66d5d4001f5980001f2e483
noncomputable def c1948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2388366678) c1948trl c1948trr
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e407c9f2e3e5b97240038000), (unpackWindows 17 3 5 0x6a5abab515695abeaf7bdef1bdc11bab520023abaaf7546ea045402a80028000), c1948t⟩
theorem c1948tll_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tll.values = true := by
  decide +kernel
theorem c1948tlr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tlr.values = true := by
  decide +kernel
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57890965) c1948tll c1948tlr (by decide +kernel) c1948tll_closed c1948tlr_closed
theorem c1948trl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948trl.values = true := by
  decide +kernel
theorem c1948trr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948trr.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2388366678) c1948trl c1948trr (by decide +kernel) c1948trl_closed c1948trr_closed
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
