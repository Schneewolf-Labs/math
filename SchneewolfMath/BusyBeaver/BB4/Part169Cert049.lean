import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1976M : Machine 4 := unpackMachine4 1036645577
noncomputable def c1976tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x748ca06b5500f79e0c41803de7800000003281015403de780b5500f79e0000000006000003ce9180000003dde5215500f79e0
noncomputable def c1976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bbce08055000038256200000e099880000382856a7bceaa6b5a9ef3aa9016a7bceaa710a9ef3aa92d6a7bceaa55881ef3ab1
noncomputable def c1976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543977) c1976tll c1976tlr
noncomputable def c1976trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x856a03dd53805a80f754ec42a03dd538b5a80f754e2ab07bbe0780555de7c26000af3a543aaac000081e8330000207958800f763e
noncomputable def c1976trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20cc0007bc3000a001eeacaac0007bc3aab0001ef0f1060007c5e2d54001f17a1550007c5ead54001f1780005de7483
noncomputable def c1976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979231921486) c1976trl c1976trr
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9eef79d3779c0038000), (unpackWindows 16 3 5 0x83315560aac56b5856a5ad710a80b556218832b5542aa2d5402a80028000), c1976t⟩
theorem c1976tll_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tll.values = true := by
  decide +kernel
theorem c1976tlr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tlr.values = true := by
  decide +kernel
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543977) c1976tll c1976tlr (by decide +kernel) c1976tll_closed c1976tlr_closed
theorem c1976trl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trl.values = true := by
  decide +kernel
theorem c1976trr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trr.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979231921486) c1976trl c1976trr (by decide +kernel) c1976trl_closed c1976trr_closed
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 1036645597
noncomputable def c1977tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf48ca0715500f79e0561803de7800000003281015403de780b5500f79e0000000006000005de9180000003dde52b5500f79e0
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x158800003822ab07bceac6aac1ef3ab101540000e0b15a9ef3aa9016a7bceaa4b5a9ef3aa9ad6a7bceaa558a9ef3aa9
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543977) c1977tll c1977tlr
noncomputable def c1977trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc56a03dd53805a80f754e2d6a03dd53ab5a80f754ec33000020780551eefc26000a0001438002dde950eaab00002078aac00f763e
noncomputable def c1977trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30cc0007bc3000a001eeacaac0007bc3aab0001ef0d5860007c5e2d54001f17ab550007c5ec554001f1780001eef483
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480288335182) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1754494141314) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73ddf77a40038000), (unpackWindows 15 3 5 0x18662aac1558562b8ad6b5a96b5016aac3315556aa2d5402a80028000), c1977t⟩
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  decide +kernel
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543977) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480288335182) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1754494141314) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 1100653257
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf032303800d00c00cc03c43cd
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 1100653377
noncomputable def c1979tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a80f7ae92d7403deb26b5d00f7ac9d57403deb240006229281000000006000070007c5c0000000ca0400000f7715
noncomputable def c1979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ba9000091ed4a40000e0aba90000382000a00014380029db7ae9ad6a03deba755a80f7ae9aeaa03deba40550000382
noncomputable def c1979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780208667369) c1979tll c1979tlr
noncomputable def c1979trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2baa8007d5e2d6a001f57ab5a8007d5ed56a001f57800000f88bad57400024780029f11d262d74001e4d805d00f8946
noncomputable def c1979trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17403b6f2eb5d0007bcbd574001ef2eba90007bcb2ea4001db880001f11483000a001eeacb5d0007bcb
noncomputable def c1979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294382942) c1979trl c1979trr
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979901999390) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf83e2203b40038000), (unpackWindows 12 3 5 0xd5755ae8b5d00baaeabaad6b5a96b5016b5d480028000), c1979t⟩
theorem c1979tll_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tll.values = true := by
  decide +kernel
theorem c1979tlr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tlr.values = true := by
  decide +kernel
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780208667369) c1979tll c1979tlr (by decide +kernel) c1979tll_closed c1979tlr_closed
theorem c1979trl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trl.values = true := by
  decide +kernel
theorem c1979trr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trr.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294382942) c1979trl c1979trr (by decide +kernel) c1979trl_closed c1979trr_closed
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979901999390) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 1100653457
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc0e33cf032cf34fcdff34c0e
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 1100653477
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c8c0e03c403003f03cd
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 1100653577
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000143b526000091e93240000e0ab5a80f7ae901540000e0aba90000382d4aa03deba400000f77152ea403deac40000003281000000006000070007cdc000198a4a0655a80f7ae9
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x255d0007bcbad74001ef2c0028007bab2ea4001d9980001f31483d498001ef2f52a8007d5e956a001f57800000f98baad7400024780029f31d26017403e651ab5a8007d5e
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2567585138974) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cc40038000), (unpackWindows 10 3 5 0x2b5d4aba01755ad655aea552ea5a9300028000), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2567585138974) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 8780661217
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x34ff1ffc43f133c7cf1cfc40f100c43313cc00300cc3330fcc30f1
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332cccb032ff3403230cb3cdf3343cdc33430dcc340cd3334fcd
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33380cec338f0e0c3b30efc38c0e003b00ecfcb0f233c83f23fcbc0e
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3fff3cfccff3033fcf3c3cccf3ff383cecf38fce03cc3f3
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 21580661217
noncomputable def c1984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ff000c03f0cfc3ff0
noncomputable def c1984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340cd3fc7ff100370cd
noncomputable def c1984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1984tll c1984tlr
noncomputable def c1984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333b00ec0c8c320038c0e
noncomputable def c1984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff33cfcf303fc0f3cf38fceff3b0f3
noncomputable def c1984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1984trl c1984trr
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tll_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tll.values = true := by
  decide +kernel
theorem c1984tlr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tlr.values = true := by
  decide +kernel
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1984tll c1984tlr (by decide +kernel) c1984tll_closed c1984tlr_closed
theorem c1984trl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984trl.values = true := by
  decide +kernel
theorem c1984trr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984trr.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1984trl c1984trr (by decide +kernel) c1984trl_closed c1984trr_closed
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 1100693217
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3cfc8c0e3c3b032ccc80f100c03300f370f2
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 8780701217
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf33fccc0ecfc8ff23c3b0f2c0cb33203c40300cc03310f34cf2
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 21580701217
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d5ed40e9da00000e08002800040e01500000e0a13980f59d99ce603d67661680000382462003d67640001eaa281000003d545400000032810000000060000055ed1800000f68ca0710980f59d9
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x84ec001eb0e73b0007ac3000a001ea8e7398007b5600007abda5f10b0007ac3c426001ed58a8c00f583e4620001ed5800280f57aa84ec000207a73b000081e01507abf0da1398007b56
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370207152158) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf53d5f57b40038000), (unpackWindows 11 3 5 0x546273b4276c42d39ce139e213462002a00028000), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370207152158) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 1100709217
noncomputable def c1988tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x213980f59d9016603d6766d0980f59d92ce603d676400000f56150000000060000000032810000c3a4a0676800f59d9
noncomputable def c1988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84ec0002078002800050eb42c000207a7680000382000b57d6764055000038285a00000e080001eac382
noncomputable def c1988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695495637465) c1988tll c1988tlr
noncomputable def c1988trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84e6001ed5ad098007b562ce6001ed58b3b00f583e016c7ab2078002d587b262da003d5eca7680007b56
noncomputable def c1988trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16c7abeb0e13b0007ac39cec001eb0ed0b0007ac301667abed580005587483000a001eaacb3b0007ac3
noncomputable def c1988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695494662998) c1988trl c1988trr
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695897286686) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7a9eaf3d59561c0038000), (unpackWindows 13 3 5 0x4e7684ec59dad0b00b69ce709ccb39da1301673b400028000), c1988t⟩
theorem c1988tll_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tll.values = true := by
  decide +kernel
theorem c1988tlr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tlr.values = true := by
  decide +kernel
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695495637465) c1988tll c1988tlr (by decide +kernel) c1988tll_closed c1988tlr_closed
theorem c1988trl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988trl.values = true := by
  decide +kernel
theorem c1988trr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988trr.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695494662998) c1988trl c1988trr (by decide +kernel) c1988trl_closed c1988trr_closed
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695897286686) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 1100717217
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33038f0e0ccf332c3c83cd00c00f1c0cb3f2
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 1100733477
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0c8c0ef0383fd3ff7cfc00c0cfc03c7ffd
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 1100773217
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23470000382000a00010380540000382646203ce34631880f38d1651c0000e0800000f35952a1803ce3440000003281000000006000001e6b1800001358ca050c880f38d1
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6468001e6ee31a00079bb8c62001e93800280079a34328001e6eca860007a4e4322001e93a31a000071e43280001c7991a000071e015003cd8b99188007a4e
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702985230) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679ac0038000), (unpackWindows 10 3 5 0x231a3234432918c5918a1912a1802a00028000), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702985230) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 1100789217
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000143a0eb000081e9da00000e08055000038275a00000e080001ead38274e603d6766d0700f59d983a603d676400034e9281000000006000000003281000003d5a5673980f59d9
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3b0007ac39cec001eb0c0028007aab9ce6001ed5800055a748383ac001eb0ed070007b5683a6001ed58002d5a7b269cec000207805b1ead81e2da003d5cd9d398007b56
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008702519326) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf53d5b569c0038000), (unpackWindows 11 3 5 0x139d9d3b41d6016d39cdd39c1d32da168380028000), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008702519326) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 1100797217
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050eb3ac0002079d6800003829ce603d676405500003829da00000e08b6700f59d9b3a603d676400055a9281000000006000000003281000003d5a55d3980f59d9
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x74ec001eb0e73b0007ac300007ab520c0028007aabb3ac001eb0ece98007b5674e6001ed5805b00f57369cec00020780029eadb262d9c001ed5a7398007b56
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008702519326) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ab40038000), (unpackWindows 10 3 5 0x273b3a76b3ac02da739ba73b3a65b380028000), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008702519326) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 1164645217
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f303383ce03cc3f2003803200c00f1c0c8c0e
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 2508645337
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf3c3b3f23038cf3ccc80f1c0c80cc00c03300f330f2
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 2508645537
noncomputable def c1996tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001038a85000071e429c0000e08000467728101500000e0a94700003820000000ca040061e319c4001918c67100004633bb00000000060000000f3bb00018001e7100001e77281
noncomputable def c1996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x294a1e31a462a1518c69190aa1e31a46a52803c6918a851e31a46552878c6918a8500f1a4642a803c691954a0007a46a5280001c790aa0007a46a528001e91954a00f1a46
noncomputable def c1996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462973237022) c1996tll c1996tlr
noncomputable def c1996trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15003c62ac05446318ab000a78c628c0004631617000a001e28c002c6318a3000b18cd178054463154e000a03cd178054000754e552918c691a94a4631a46015078c553800000f1617
noncomputable def c1996trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x154a46318d3a52918c634ca8546318d3552878c634e94a1e318d342a918c634e94a00f18d32a1478c634d0aa00f18d35528001e2ee94a00078bb552803c634d0aa1e318d3
noncomputable def c1996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722896713915) c1996trl c1996trr
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1145219258950) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118cc079c6313c6203c40038000), (unpackWindows 7 3 5 0x14a5154a21542a1402a00028000), c1996t⟩
theorem c1996tll_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tll.values = true := by
  decide +kernel
theorem c1996tlr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tlr.values = true := by
  decide +kernel
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462973237022) c1996tll c1996tlr (by decide +kernel) c1996tll_closed c1996tlr_closed
theorem c1996trl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trl.values = true := by
  decide +kernel
theorem c1996trr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trr.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722896713915) c1996trl c1996trr (by decide +kernel) c1996trl_closed c1996trr_closed
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1145219258950) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 3788693217
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf3c3b3f23038cf3ccc83cdc0c80f100c033003370f2
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 3788773217
noncomputable def c1998tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001038a86000071e431c0000e0800546319c501500000e0a94700003820014001e7140001e77281000119dca040004633ba80000000060000000f3ba80000000ca040051e319c5
noncomputable def c1998tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x294a1e31a462a1918c69190ca1e31a46a52803c6918a861e31a46652878c6918a8600f1a46432803c691994a0007a46a5280001c790ca0007a46a528001e91994a00f1a46
noncomputable def c1998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737851143966) c1998tll c1998tlr
noncomputable def c1998trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15003c62cc05446318b3000a78c628c0004631517000a001e28c002c6318a3000b18cd178054463164e000a03cd178054000764e652918c691a94a4631a46015078c593800000f1517
noncomputable def c1998trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x194a46318d3a52918c634ca8646318d3652878c634e94a1e318d3432918c634e94a00f18d32a1878c634d0ca00f18d36528001e2ee94a00078bb652803c634d0ca1e318d3
noncomputable def c1998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723165149371) c1998trl c1998trr
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153809193542) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118cc079c6313c6203c40038000), (unpackWindows 7 3 5 0x14a5194a21942a1802a00028000), c1998t⟩
theorem c1998tll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tll.values = true := by
  decide +kernel
theorem c1998tlr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlr.values = true := by
  decide +kernel
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737851143966) c1998tll c1998tlr (by decide +kernel) c1998tll_closed c1998tlr_closed
theorem c1998trl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trl.values = true := by
  decide +kernel
theorem c1998trr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trr.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723165149371) c1998trl c1998trr (by decide +kernel) c1998trl_closed c1998trr_closed
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153809193542) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 8908645217
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cf3038f0e33cf332c3c80f100c0330c0cb3f2
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 10188645217
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc8c0e33cf03200c033103c4cf2
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 15308645337
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff3c3b3f23038cf3ccc80f1c0c8ccc00c030c3f330f2
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 15308645537
noncomputable def c2002tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29e7740ea51c0000e08002800040e01500000e08000000328100013b8ca054a70000382001a78c67100004633bb4001a001e7100004677180000000006000001e77180000003ceed0006c6319c4
noncomputable def c2002tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x552878c691a94a1e31a46429478c691954a00f1a46a52803c69194aa1e31a46429403c691954a0007a46a528001e91a94a000071e42940001c7954a000071e52a8001e9194aa00f1a46
noncomputable def c2002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744977422) c2002tll c2002tlr
noncomputable def c2002trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5446318ab2a1403c62ac0541e318ab000a001e28c00000f1697000118c5a5c002c6318a3015003cd578a851e3154e2a1518c553a94a4631a4652a918c691954a4631a462a14001d538054463355e
noncomputable def c2002trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x552918c634e94a46318d3429518c634d54a1e318d3a52878c634d4aa46318d3429478c634d54a00f18d3a52803c634e94a00078bb4294001e2ed54a00078bb52a803c634d4aa1e318d3
noncomputable def c2002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722970286251) c2002trl c2002trr
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143877081670) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46773cef18cc079c6313c6203c40038000), (unpackWindows 8 3 5 0xa528aa514aa214a2a1402a00028000), c2002t⟩
theorem c2002tll_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tll.values = true := by
  decide +kernel
theorem c2002tlr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tlr.values = true := by
  decide +kernel
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744977422) c2002tll c2002tlr (by decide +kernel) c2002tll_closed c2002tlr_closed
theorem c2002trl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002trl.values = true := by
  decide +kernel
theorem c2002trr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002trr.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722970286251) c2002trl c2002trr (by decide +kernel) c2002trl_closed c2002trr_closed
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143877081670) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 21708645217
noncomputable def c2003tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2108000061e942000018780029deb40e94180000e08002800040e000af7ad0380003d6328101500000e080003deb180000000006000001deb1800000000ca061060000382
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21081def83e942077be0f912800ef83e842003be0fa50800ef83e2a2403be0fa508000783e44a0001e0f80543def92e015003be4b80541def92e8420001e0f8a89000783e
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1178968524318) c2003tll c2003tlr
noncomputable def c2003trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x112800077b3842003bdf0e10800077b3000a001de8c002bdef7a39420001decca893def83e000003bd65e5083def83e2a2477be0fa1083def83e44a0f7be0f80003def597
noncomputable def c2003trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15077bdf2c0543def7cb9420f7bdf0d1283def7c32a24f7bdf0d1281def7c32a2477bdf0e1081def7c344a003bdf0ca8900ef7c3942077bdf0e1083def7c3
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544769103811) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1178999912510) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf7bcef780ef7bd677ac0038000), (unpackWindows 7 3 5 0x54491284a10842002a00028000), c2003t⟩
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tll.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlr.values = true := by
  decide +kernel
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1178968524318) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trl.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trr.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544769103811) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1178999912510) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 22988645217
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ca0000187800280ef92e000a000103a108000061e94200001878054000038284180000e080001deb2810000000060000000032810000f7aca065060000382
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x942077be0f8b281def83e2ca003be0f805900ef83e842077be0f8059000783e842003be0fa508000783e000af7be4ba108000783e2ca0001e0fa50800ef83e
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702478638) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x842003bdf0e50800ef7c38420001dece50800077b32ca0001decc00000ef5970000f7bd65cb283def83e8420f7be0fa5083def83e0164f7be0f800280077a3
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29def7cb000af7bdf2e5083def7c32ca0f7bdf0c0593def7c32ca077bdf0c0591def7c3016403bdf0e1081def7c3942077bdf0e1083def7c3
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766652643267) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23922145342) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3def3bde03bc0038000), (unpackWindows 6 3 5 0x591650942108400028000), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702478638) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766652643267) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23922145342) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
