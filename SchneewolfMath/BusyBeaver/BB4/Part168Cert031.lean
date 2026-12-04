import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1864M : Machine 4 := unpackMachine4 520981397
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa92bb5db0aaa1dad76c2aa8d6b5db0aaa5dad76c0154001dc500003a577140000000060000039071800000ec1c60000800ed76c
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaa35aede12aa92bbb68400800eede12aa876bb7840555dc8a1d0000000ca0400020e32810001838ca0405535d8a1d
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x553603b5ae80001dd8816000ad74aea810d80076ba000a0001438002b90750e2a8a0000e080005dc83820000d760e08002bb0750e
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555dae953000a03bb0ac0001daec430154d6ba54d54dba576ba5536d6b5ae954dddad6ba55372bb5ae80004aee403
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1463943878330) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927028705) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x1aec3a576ba52bbaed735ae3b5c03ba576ddad6b5a76b4076ddc8760ee41c0038000), (unpackWindows 5 3 5 0x1554002002a80028000), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1463943878330) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927028705) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 520989397
noncomputable def c1865tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x700eb66c01500000a06f741d6b8c82dd075ae3225741d6b8c80150b67632257400078c8bdd0001e32005400076140000000060000033071802dd0001e32112a00078c8
noncomputable def c1865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x112bad71ba12deeb5c6e86f7b80f1ba12dee03c6e8657b80f1ba1016eb5c6e840542d9891d016e03c6e86f74000091d0001838ca06574000091d44a8000247512b80f1ba1
noncomputable def c1865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1865tll c1865tlr
noncomputable def c1865trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b30740e00007661c580002d98382ba240000e0a5490000382000a000103800700ecde12dd075b25d6f7400eb92dbdeeb5c6e84002b3b1ba1ba2403c6f44a828000382
noncomputable def c1865trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280ecc23000075b30ec05bad9d44695ee75ad11af7b9d6b4462a2475b3b8a57b8007446bdee001d11912b800744603b6001d6cae8900eb5b22dee001d118b7b9d6b446
noncomputable def c1865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3197871618606) c1865trl c1865trr
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575820069793) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2d9d5b3075b00761d6b01d6cc1c0038000), (unpackWindows 14 3 5 0x2f7bcaf72dee895c05ba254ba24003af744ae82dd002a00028000), c1865t⟩
theorem c1865tll_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tll.values = true := by
  decide +kernel
theorem c1865tlr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tlr.values = true := by
  decide +kernel
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1865tll c1865tlr (by decide +kernel) c1865tll_closed c1865tlr_closed
theorem c1865trl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trl.values = true := by
  decide +kernel
theorem c1865trr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trr.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3197871618606) c1865trl c1865trr (by decide +kernel) c1865trl_closed c1865trr_closed
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575820069793) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 521013397
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4801cd39f052923a134e7c00014e71664a0a54a34e84e5429529b3a13950014a0001ce1400000e71b3850000039c1c3000000000000c0000003881c3000000166500c00000538859928
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x29529b3885564a54a34e7155900528d39c5874014a2166554100529c599550400002166501500001c599405400007070c501000000003140400002070c5010000194031404014a6ce2161d
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1417339208961) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14d39c6ca8049f0001cd3a000156650283800001ce7121654a55c6ce8488000500000a0e00014e207283800006ce2070214a48e84e7dc452850000070200000d39c1c08000539c1ca0e
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1cd39c4b0052a134e712c000071b388030001401ce70ac52953a139c2b14a54e716299952951cd3a1722927db3a134e8014a84e7125614a54e2162999529584d3a172
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 181003694394682) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77316988785) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x1b3a134e84d39c39c6dc59921664e7163885966503a139c6ce84d38734e00738e84d00735b38839c1ce2070001c0000), (unpackWindows 7 3 6 0x529514a48001229528014a000140000), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1417339208961) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 181003694394682) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77316988785) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 521029397
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c4c3cc03f30cfcc30330cccc000c000f00033003cc
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8cc0d30c34cf0d003c403f130cc40f3133cc4c00d
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfcb30f20f3cb3cf2ccccb3f32030c83c32cf0c830f2
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c03030cc0c0f030f03830cecffc8300e030383cce
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 521037397
noncomputable def c1868tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031030c4cfcc30f300fcc000c40ccc3333000cc000c000f03033003cc
noncomputable def c1868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb303233034c30d33c3400f100fc40f3100cc4c33133cc4c00d
noncomputable def c1868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1868tll c1868tlr
noncomputable def c1868trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f20ffcb3cf2cc3c83cf20cfc83f32cfcc833320f0cb3c32cccc830f2
noncomputable def c1868trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030f00c03030cc0c30ce0f3380c0e00038300e0f0383003
noncomputable def c1868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1868trl c1868trr
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1868t⟩
theorem c1868tll_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tll.values = true := by
  decide +kernel
theorem c1868tlr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tlr.values = true := by
  decide +kernel
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1868tll c1868tlr (by decide +kernel) c1868tll_closed c1868tlr_closed
theorem c1868trl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868trl.values = true := by
  decide +kernel
theorem c1868trr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868trr.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1868trl c1868trr (by decide +kernel) c1868trl_closed c1868trr_closed
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 521069397
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c40fcc33f30c0313333003cc000c000f030330c3cc
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d300f4cc3d30cf400f130cc40f3133cc403f1
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc83cf2cf3c833f2cfcc830f2030cb3c32ccccb30f2
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f338330303c0c3c0ecffc8300e0303830ce
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 521077397
noncomputable def c1870tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa962ed76c01540000a04aa91dad76c2aa4d6b5db0aa95dad76c0154001dc500003b177140000000060000039071800000ec1c60000800ed76c
noncomputable def c1870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa2800038200017720e08aa935aedf12aa576bb7c4aa962eedf10154d762a7400800eede10000838ca0400060e328101557722a74aa91daedf1
noncomputable def c1870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1870tll c1870tlr
noncomputable def c1870trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x152dddad6ba54b78bb5ae952d80ed6ba54b676b5ae952db5ad6ba00007762058002b5d8baa000a0001438002b90750e000aec1d43810d80076ba
noncomputable def c1870trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaab5aee632aab76bb98c05535aec4b015576bb12caaa9daee632aab8bbb88c00280eec2b0154d7725580555ddc95600018bb900c0001daec43
noncomputable def c1870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1455384786618) c1870trl c1870trr
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56460162) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x35d8762f8bbaed735ae3b5c03bb176ddad6b5a76b4076ddc8760ee41c0038000), (unpackWindows 5 3 5 0x1552002002a80028000), c1870t⟩
theorem c1870tll_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tll.values = true := by
  decide +kernel
theorem c1870tlr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tlr.values = true := by
  decide +kernel
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1870tll c1870tlr (by decide +kernel) c1870tll_closed c1870tlr_closed
theorem c1870trl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trl.values = true := by
  decide +kernel
theorem c1870trr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870trr.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1455384786618) c1870trl c1870trr (by decide +kernel) c1870trl_closed c1870trr_closed
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56460162) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 521093397
noncomputable def c1871tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc33f3003cc30330cccc30f3033f003fc030f0000c000f00f3c03ff0
noncomputable def c1871tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3d303f4cc3d03fc4c03d30cf4cf31003c4c331330c4033103cc403f1
noncomputable def c1871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1871tll c1871tlr
noncomputable def c1871trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf2cf3c830f2ccccb3f32cc3cb3032030c80ffd00ff4c3fd33ff73c32
noncomputable def c1871trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf030fc0c3fce0f33833ce0cc0c0c0e0f03b3ff2ccfc83ff20c03830ce
noncomputable def c1871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1871trl c1871trr
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1871t⟩
theorem c1871tll_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tll.values = true := by
  decide +kernel
theorem c1871tlr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tlr.values = true := by
  decide +kernel
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1871tll c1871tlr (by decide +kernel) c1871tll_closed c1871tlr_closed
theorem c1871trl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trl.values = true := by
  decide +kernel
theorem c1871trr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trr.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1871trl c1871trr (by decide +kernel) c1871trl_closed c1871trr_closed
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 521101397
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb582d6b66401500000a04b581d6b664001cb5ad9900572d6b664001c03ad9900071d6b6640000000060000032c71800150001d8500571d6b664
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d60b5b3364b581d6ccd9001cb5b33640572d6ccd9001c03b33640071d6ccd90001638ca040542d9699d000acb4ea840571d6ccd9
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec9d6b5b22bb275ad6c80ec80eb5b22bb203ad6cab0c80eb5b200007659c580002d967160000b658e08002800040e000acb1d0380ec80075b2
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16ab5b2d0c0001d6cb3b0000b5b2cec002ad6cb3b016ab65a138002ad9675603b2b5ad6c8aecad6b5b2ac32b5ad6c800280ecb23
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2958323791282) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595266) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16cb2d6c3ad803b16b59d6b01d6cb1c0038000), (unpackWindows 7 3 5 0x2d4b5800ae001c02a00028000), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2958323791282) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595266) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 521109397
noncomputable def c1873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c40fcc33f30c0313333003cc000c000f030330c3cc
noncomputable def c1873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d300f4cc3d30cf400f130cc40f3133cc403f1
noncomputable def c1873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1873tll c1873tlr
noncomputable def c1873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc83cf2cf3c833f2cfcc830f2030cb3c32ccccb30f2
noncomputable def c1873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f338330303c0c3c0ecffc8300e0303830ce
noncomputable def c1873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1873trl c1873trr
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1873t⟩
theorem c1873tll_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tll.values = true := by
  decide +kernel
theorem c1873tlr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tlr.values = true := by
  decide +kernel
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1873tll c1873tlr (by decide +kernel) c1873tll_closed c1873tlr_closed
theorem c1873trl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trl.values = true := by
  decide +kernel
theorem c1873trr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trr.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1873trl c1873trr (by decide +kernel) c1873trl_closed c1873trr_closed
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 521117397
noncomputable def c1874tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3330c0cc0333000cc0f3c33cf0c03330cf0cc3c00cf0303c00030003c300f00c3c0ccf0
noncomputable def c1874tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1c3cc4cf3130cc40331c0cc40f31300c70fcc33f30c3cc00f3303cc03f30cc31
noncomputable def c1874tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c1874tlll c1874tllr
noncomputable def c1874tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3d300f7c03dc3fc733f103fc4cff130fc403f1c0fc70cf1303c40cf1333c433f1
noncomputable def c1874tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c32c30c8cc32cc0c8c3fd33ff40c3200ff4c0fd333f4cf3d30cf7c33df3cf703fd
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248893) c1874tlrl c1874tlrr
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1874tll c1874tlr
noncomputable def c1874trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03b3ff20c03b33f2cf3c833f20ffcb30f2cfcc830f233ccb333203ccb0f320fcc83cf2
noncomputable def c1874trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ce0fc3b3f0ec3c3b330e03c38cf0e30c38030ec0c383c0ec3038cc0ecf038330e
noncomputable def c1874trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c1874trll c1874trlr
noncomputable def c1874trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f03ccc0c0f0330c0c0303c0c0c33030ff3833ceccf3b3cce3c3383cce3f33b3fce
noncomputable def c1874trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0c33c3ccf0f0fc3cf30cf0c30f30c30c30fc0f3f03cc30cfcc3
noncomputable def c1874trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c1874trrl c1874trrr
noncomputable def c1874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1874trl c1874trr
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c1874t⟩
theorem c1874tlll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlll.values = true := by
  decide +kernel
theorem c1874tllr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tllr.values = true := by
  decide +kernel
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c1874tlll c1874tllr (by decide +kernel) c1874tlll_closed c1874tllr_closed
theorem c1874tlrl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlrl.values = true := by
  decide +kernel
theorem c1874tlrr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlrr.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248893) c1874tlrl c1874tlrr (by decide +kernel) c1874tlrl_closed c1874tlrr_closed
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874trll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trll.values = true := by
  decide +kernel
theorem c1874trlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trlr.values = true := by
  decide +kernel
theorem c1874trl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c1874trll c1874trlr (by decide +kernel) c1874trll_closed c1874trlr_closed
theorem c1874trrl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trrl.values = true := by
  decide +kernel
theorem c1874trrr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trrr.values = true := by
  decide +kernel
theorem c1874trr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c1874trrl c1874trrr (by decide +kernel) c1874trrl_closed c1874trrr_closed
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1874trl c1874trr (by decide +kernel) c1874trl_closed c1874trr_closed
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 1864965397
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c0cc000c00330c0cc0c031
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303f33030303f330e0c03b300e0cc383303
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 3144965397
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c40fcc33f3003cc000c0c0cc33330c3cc
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccb3032cf0c8cf3100cc4c33103cc400f1
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1876tll c1876tlr
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0f030fc0c0c030f03800030cc0f3ff2ccfc83ff2cf3c830f2cc3c83cf20cfc8300e
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 8264965397
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1cc0c8cc3130cc4cf3130f30cfcc000c0c0cc33330c031
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030303c300e0f0383303cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 9544965397
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c320c0cb303233cc4cc3130cc400f1000c4c3cc33f30c0cc000c000cc33330c031
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c0c0f00c0c00030300c33030c03b33f2cffcb30f2ccccb3f32cf3c83c0e
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 22344965397
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1cc0c8cc3130cc4cf3130f30cfcc000c0c0cc33330c031
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03030fc300e0f0383303cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 712973397
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccccc32cf34fcd303b0f1c0c40f1033003033c3cf0c3303cd
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 712981397
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103330cc00c0cf0f3c0031
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333038333ccccfcdc3343cdcf34c32
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 712989397
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3fc7ff10fc40f1c3c73f1c333cf003330f000c00f033c3031
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f33b0ce3338333303803230c8fcd0f373cdff340ce
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 713013397
noncomputable def c1883tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c1883tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c3ffc0030c30c30fcf0cfcc0ff303c3c0f3f0
noncomputable def c1883tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1883tlll c1883tllr
noncomputable def c1883tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1330c4c33133cc4cfcc30330cccc30f30c031
noncomputable def c1883tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c34cc0d30c34cff1033c4ccf130fc4c00d
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1883tlrl c1883tlrr
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1883tll c1883tlr
noncomputable def c1883trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30f3433cdccf343ccd303340ccd333373ccd
noncomputable def c1883trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2cc3cb3cf2ccfcb3332cff373032cf0cb3f32
noncomputable def c1883trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1883trll c1883trlr
noncomputable def c1883trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cce0fc3b3f0ecc338330ecc0383c0ecf03b330e
noncomputable def c1883trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccf33330fccf3c33cff380c330f0cc3333
noncomputable def c1883trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1883trrl c1883trrr
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1883t⟩
theorem c1883tlll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlll.values = true := by
  decide +kernel
theorem c1883tllr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tllr.values = true := by
  decide +kernel
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1883tlll c1883tllr (by decide +kernel) c1883tlll_closed c1883tllr_closed
theorem c1883tlrl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlrl.values = true := by
  decide +kernel
theorem c1883tlrr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlrr.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1883tlrl c1883tlrr (by decide +kernel) c1883tlrl_closed c1883tlrr_closed
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trll.values = true := by
  decide +kernel
theorem c1883trlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trlr.values = true := by
  decide +kernel
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1883trll c1883trlr (by decide +kernel) c1883trll_closed c1883trlr_closed
theorem c1883trrl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trrl.values = true := by
  decide +kernel
theorem c1883trrr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trrr.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1883trrl c1883trrr (by decide +kernel) c1883trrl_closed c1883trrr_closed
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 713021397
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3103cc40fcc303300ccc300c4fcf00cfc0f0f0000c030f00f3c03ff0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f330ffc8300e00ccf30320fcc833cd03c3403cd03f3433f2
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 713029397
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccc30f30c0cc3ffc000cc033303cf03f3c0f0f0000c030f0033c0f3f0
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd33334c30d30034cc0d33c3400f100fc4c331300c4cc3133cc40ff1
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f32cfccb3332cf0c8333203cc83032cc0c8cfcd30f3433cd0ff343c32
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33330fccc3fce0f33833ce00ccc3c0e03c3b3ff2cf3cb33f20c03830ce
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 713069397
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f1c3c703d03330cc00c0cf0f3c3031
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf333038cce3ff7ffd30cbcce
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 713093397
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc40fcc300c400f103fc03ff0000c0f0f00cfc0c0cc
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc33ce0ff38333333ff7303230ff433fd03ff4300e
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 713101397
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc7cf1c3c4cf10fc703103330cc3fc003033c3cf0ffc00f1
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccffcef338fce0ccfc0e30c8c0e3ff70fd0ff73fdfff4cce
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 713109397
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff40ff1300c400f1303f43ff03033033f0000c0f0f003fc00fcc
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f330cf380fce0ff380ff20ffcb303203ff4cffd0cfc8300e
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 776965397
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f038c32303833333c40f1c3c70cc00c00ccc0c7cf1
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 8520965397
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c73032300c4cc3133cc433cc33f30c0cc000c00c30333303fcc
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f0c0383c0e0ccccf3f2cffc8fcf2cfcc8f0f2ccfc8fff2
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 9800965397
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320fcc8c031030c400f100f3033cc000c0c0cc033300fcc
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03330cccc0f330cfc83ff23c3c83cf23f3c8300e
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 2184965397
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c70cc00c30300333031
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333303bc0e0cccf33
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 3464965397
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff3330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 8584965397
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038c031003c730323c033f00c000c0000c0c030c0cc
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0003c300f3c03c33330c0ccf033fc0ccf0f3
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 11144965397
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fcccc0ec3c4c32c0c403003330cc03c7c0e
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 16264965397
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cf103c70f1f3c7cccc0c70cc00c00cc3333c31
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfff3333cf333f0383333ccfcf3
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 1032973397
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c403f133330c031003c70cf03033300f0000c30030033c00ccc
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330f33b3cce00ccf300e0c33b303230034c30d0c03b30ce
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 1032981397
noncomputable def c1899tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5cc81f41f40f203e27d07d03c48a81f41f40f203e21d07d03c88f88741f40f053207d07d03c00015f41974c000001d07d01400049f41954a0014c0001d0140000000000c0000007d02430088f680007405000177d065d30
noncomputable def c1899tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x88f88741f3d0522a07d07cf415cc80741f3d0522a01d07cf4114c80741f3d0603e21d07cf4180f8800073d040000419752150053107d0809400000000c501005300000140623da00000501000010243140623e20001cf41
noncomputable def c1899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 602405620666428) c1899tll c1899tlr
noncomputable def c1899trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3e23c0000687800177d064c5600014000030385305000007023da1400001c0800057d024c0e0173107d0819400004197525d0122907d0819623e27d07cf415cc81f41f3d0603e27d07cf410000106555d2400127d064a75
noncomputable def c1899trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3203d07d07e2cf88f41f41f8b0173107d0660c048a41f419830053107d0660ca80f41f41f8b0001401d07cccf88f41f4227e0000107d0240ca80f41f4227e3203c01d089f8f88f0074227e3203d07d089f8f88f00741f6b
noncomputable def c1899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184782385586814) c1899trl c1899trr
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91399001722689) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x7d07c741f7d06507d000741f4090001c0000), (unpackWindows 16 3 6 0x88f8a03e25cc80532048a8223da0005c00123e23cc80f2a03c05cc00530048a000140000), c1899t⟩
theorem c1899tll_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tll.values = true := by
  decide +kernel
theorem c1899tlr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tlr.values = true := by
  decide +kernel
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 602405620666428) c1899tll c1899tlr (by decide +kernel) c1899tll_closed c1899tlr_closed
theorem c1899trl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trl.values = true := by
  decide +kernel
theorem c1899trr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trr.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184782385586814) c1899trl c1899trr (by decide +kernel) c1899trl_closed c1899trr_closed
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91399001722689) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
