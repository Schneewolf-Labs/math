import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c1368M : Machine 4 := unpackMachine4 8975469137
noncomputable def c1368tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5df2001e7500549e718dc4df338c66b177cce319ac4df2001e7500004633894000a001e6900004671180000000006000001e71180000003ce250002ce319a4
noncomputable def c1368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29e7148d000b19c523400000032810001388ca04002800048dcaee03ce390a9bc6338e4015319c6372f95c6718dc2a6e03ce3932bbc6338e4
noncomputable def c1368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3269978429660) c1368tll c1368tlr
noncomputable def c1368trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137c9e715c55df279c57172bb8007cb92a6f38c72e72bbce31cb9015318baec6f95c62ebb15df20002a7405480eebb1be5603baec4a9b8007cb9
noncomputable def c1368trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa964e3174fcad938c5d3ef95c6336462a58001dd3f2b6000774f015203cd91af9580f36465df319c57140548000382be6a0000e08054c633646
noncomputable def c1368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339164136901) c1368trl c1368trr
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339090274973) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118cc079c6713ce338c40038000), (unpackWindows 8 3 5 0x5df29be72bb9537be5602a40028000), c1368t⟩
theorem c1368tll_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tll.values = true := by
  decide +kernel
theorem c1368tlr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tlr.values = true := by
  decide +kernel
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3269978429660) c1368tll c1368tlr (by decide +kernel) c1368tll_closed c1368tlr_closed
theorem c1368trl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368trl.values = true := by
  decide +kernel
theorem c1368trr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368trr.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339164136901) c1368trl c1368trr (by decide +kernel) c1368trl_closed c1368trr_closed
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339090274973) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 10255469137
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0323f0c833fd0c0f43c3d0fff403fc003c430fc000c00ff00f3f00ff1
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc0cff0c3fcf0ff333cffcef003cfcce3fcc8f0ce3cf3bcc0f
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 14095469137
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaa20001b90000000328101520cf76e0b75000dec42a5c0067b100028007aa4016e06f76a000000f5994000000006000001eb31804ba20003272ea880006b4
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb75000d8f72dd400663dc05b81bd56e016e0cf55b8a9700078d7000adeeef740548000382000a00012340029eb348d000b9eeee9405480f574e
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90583681) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x67a06f400c80f53d6600340038000), (unpackWindows 6 3 5 0x5b952e2dd402a40028000), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90583681) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 20495469137
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f403fc003c40ff103fc0fff0000c0f0f03cfc030fc
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff00ffc0fff0ffcf3ce0fff4f0323c338ffce
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 23055469137
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d0cff43ffc003c40ff100ff033fc000c00ff00c3f00ffc
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fff3ffcffcef00ffc0ff3ffc8f0ce3c0c8f0f23cfc8f3ce
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 1327469137
noncomputable def c1373tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03f030fc3ffc3fff0f00f0f3f0fcfc0f0f0000c3c030fc3c00ff0
noncomputable def c1373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffcffff00ffcf3ff03ffc0cff0f3fcfc3f003fcf0ff3f3fc
noncomputable def c1373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c1373tll c1373tlr
noncomputable def c1373trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffdffff4f3fdfcff43ffd0c0f7f03d3c3c7f0f103fc433fd
noncomputable def c1373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cffff3ffffefc03ff0cf3cffbf3fefc0c8f0fefc3f8fffe
noncomputable def c1373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1373trl c1373trr
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1373t⟩
theorem c1373tll_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tll.values = true := by
  decide +kernel
theorem c1373tlr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tlr.values = true := by
  decide +kernel
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c1373tll c1373tlr (by decide +kernel) c1373tll_closed c1373tlr_closed
theorem c1373trl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trl.values = true := by
  decide +kernel
theorem c1373trr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trr.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1373trl c1373trr (by decide +kernel) c1373trl_closed c1373trr_closed
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 2607469137
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa79c5236eb70000a9d0001388ca052d700079d40000000ca04002800048d2a5a03cf2e137580f3cb8bdd603cf2e000000f3894000000006000001e71180000a001e692eb700079d4
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdd6001dd3ca96800774fbdee03cd798a9b80f35e64dee03cd799375800774f6baa0000e0805480003825baa0000e0af7b9e79bad2a6e79e6eb537b9e79bad015279e6ed405480f36c6
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1294664207005) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679c40038000), (unpackWindows 11 3 5 0x17bdd37b95374b5d75b8a96deeb4dd602a40028000), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1294664207005) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 7727469137
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd0f0f433fd03fc403fc003c4303d0c3f0f33c3fcf0f03c000c00ff03f0f03cfc
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfff33ff3cfffc3ffc0ffcc3ff0cf3fff8fcfe3cff8ff323f0c8f3323c3fbf00f
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 2) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 9007469137
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33d0c0f4f03d003c43ffc3fff00ff13cff003fc0cff030fc000c00ff03c3f00ffc
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf3fffcffc03cf3fe3fffbf0cffffcbf0f2fcfc8f0320cff43ffdfc0c8f0fe
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 2) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 14127469137
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa96af2bcbc2a5b5caf2f0054e579bb4000abcde690002d7379a401520ae6ed000066f38944b5e0002a700005e71180000000006000001e71180000003ce25000280079a4
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa96af377cf2a5b5cddf3c054e6f36c601520000e0805480f36c62a5a001df3c002800048d000a79c523400000032814b5f95e57712d782b95dc0001388ca04002de7148d
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727594392764) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2b9caf35cdd79b8015cde603cef389e71ae56bcac0038000), (unpackWindows 4 3 5 0x2a5a02a40028000), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 2) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727594392764) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 15407469137
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15279e6ed0002cf379a44b5f3cde6b16d7cf379ac000003ce25000066f3894000000006000001e71180000179c460000280079a4
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32817adb9bcf2f12d780079d45b5e001e751eb680f3cbc015379e6ed1af5de79bb42a5a03cf2f0a96e6f3cbc
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852639255476) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d7de795dd4b5e79e57756d79e795dd4b5f79e57752d78000a9d000a00012340029e7148d000b79c52356d78000a9d
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eb6cf377cf2a5a001df3deb680077cf2a5b3cddf3daf580f36e66bea0000e0805480f36c601539bcdb19af5e6f36e6
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81932929) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e793cf33cdf37980f3bce279c40038000), (unpackWindows 8 3 5 0x5b5e96bdeb6952d6bd602a40028000), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852639255476) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81932929) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 20527469137
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc003c4f3fc03ff03ffc3c3f003fc000c00ff00c3f033fc
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffcfffefc0fff0ff3c0c8f0fe0c0f433fd0fff4f3fe
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 23087469137
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff40ff10c0f403fc000c00ff00c3f000f1
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff0fffcffcfffe3c0c8f0fe3cffbf03f
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 1295469157
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3fdf0c8ccec3c4c3d00c0cfc03c43fd
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 2575469157
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c403100c0cfcf3f0c31
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef33bffd0ff73fd3ff7c32
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 8975469157
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b00ff0c8ffdfff4cce30f7c3103c7cfc00c0cfc30c43fd
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 15375469157
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33bffdcff4ffdf0c8c3d03c70f130c403033f3cfcf0c43fd
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 20495469157
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff7c3233380f100c0cf033f0c3d
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 21775469157
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bccefff43fd3ff7c3230f4cf1f3c7cfc00c0cfc03c7c3d
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 23055469157
noncomputable def c1387tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc43ffc003c433fc000c030fc00ff00ffc
noncomputable def c1387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc830f23c3c83ffd00ff433fd03ff4f032
noncomputable def c1387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1387tll c1387tlr
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff33fffc0fff00fcc0ff30ffcffce3cf383fce3c3383ff23ffc830ce0cf38c03f
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1387t⟩
theorem c1387tll_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tll.values = true := by
  decide +kernel
theorem c1387tlr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tlr.values = true := by
  decide +kernel
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1387tll c1387tlr (by decide +kernel) c1387tll_closed c1387tlr_closed
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 1327469157
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fbffd0ff4ffdf0c8c3d33c7cf1f3f0030c0c0cfc03c7c3d
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 2607469157
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c0cfcf3f0c31
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3fbffd0ff73fd3ff7c32
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 3887469157
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfec0c8ffdfff7c3230f7cfc03c7cf000c0cf033f03fd
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 9007469157
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3233f8c3d00c0cfc03c43fd
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 15407469157
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc323ff7ffd33f80f130f7cfc00c0cfcf0c43fd
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 16687469157
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ffff7c3233f8c3d0ff7cfc00c0cfc03c4ffd
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 20527469157
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233f8c3d00c0cfc03c43fd
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 23087469157
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233f8c3d00c0cfc03c43fd
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 1295469177
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc7cff13ffc40ff1c03c7c0f1c3fc730fc000f030fcc0fc00030c00c003f0f0fc000f1
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cff003c00cfc0f3bf0ce00f3bc3cec03c8f032003cb33fdcc0f433fdfcff4f0ce
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 7695469177
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfffcbf32f3c83ce3cf40f130f4cfc00c03303ff3c32
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 8975469177
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c0cfcf3f0f31
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ffce033c3ce30f7c3df0c8fce
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 15375469177
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff0c83ce03c403033f0c3d
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 20495469177
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03f003fcf0ce0cff4f03200f3800f103fc403f0000c0f0f00c3f0303d
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 23055469177
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc8f3f23c0c833fd0fff4f0f203fc43ffc003c430fc000c00ff00cff0303d
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffff3ffc03ff003ffc0fff0ffc0fce3ff3803ce3ffc8f0ce3cf3bc03f
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 415469177
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38303fccbcf2ffc8c3d3cf4ffc00c0cfc03c7c32
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 607469177
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0fff2fccbcf20f38c3d3cf4ffc00c0cfc03c7c32
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 1119469177
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38333fccbcf2ffc8c3d3cf4ffc00c0cfc03c7c32
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 1247469177
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30f3bcf2ffc8333f0c8c3d3cf4ffc00c0cfc03c7f32
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 1327469177
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fcf0ff033fc00ff0f0fcfc3f0c3fcf03f3c03c303f00ff0000c3c030300f030fc
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff43ffd0c0f7f0f103fc7f03d003c4fffcffff3cffc03ff0cffc0fff0f0f1
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fe00ff833fefffc83ff23ffc8f0fefcfc833f23cfc8f0f2fc0c830f2fc3c80ff2
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcffcf3c33cf3cf3c3fcf3c33ff00f0c33cfffe03ff83ffeffffbf0cf
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 2607469177
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1938ca04002800048d5d8a0000a066bb00002810000000ca040f600078cc294a0000a0400280078a4000000006000006f27180000078ef2f2c528000281
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e001d91ca9a9e3b667001e03c76caac980075c664d60002c7c0004779382000003c5e58054800038203d8000267535600f19ed7b260000e08054c779a9e
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787641485) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1dc77901e3bc9c0038000), (unpackWindows 13 3 5 0x4d762a6b564c007a6ac03d8c9ac054aec5b14a52940028000), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787641485) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 7727469177
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c833fd3c0c8303d003c40ff10f0f430fc3f0f0033c0c0f0003000fc0003c3c0f03cfc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33ff30f0c33cfc0ffc03c3c0fff03c300f3f3f803fe0c3f800f2033c800fe3c3f8f00f
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 9007469177
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103ff03ffc3fff003fc0cff030fc000c00ff03c3f0f3fc
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c830f20cff43ffd3c0c80f3d0fcf4333d3c0f4033d3ccf4ff3d
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff8f3fefffc8f0fe00ff80ff20ffc8f3f2fc3c833f2fcfc8fff2
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcf3cf3ff3cf0ff3cf0cffc33ff00f0fff8fffe0c33c33cf
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 15407469177
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefff8c3df0f7cfc00c0cfc03c7c32
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 20527469177
noncomputable def c1411tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff033fc3cff0f0fc000c00ff00c3f003fc
noncomputable def c1411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc83ffd3c0c8303d3fff000f103fc433fd
noncomputable def c1411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1411tll c1411tlr
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf3fffc3fc33fffcffc30ff3fffbf03f03ff803fe0cff8f3fe0fff8f0ff
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1411t⟩
theorem c1411tll_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tll.values = true := by
  decide +kernel
theorem c1411tlr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tlr.values = true := by
  decide +kernel
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1411tll c1411tlr (by decide +kernel) c1411tll_closed c1411tlr_closed
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 23087469177
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83fe03c403033f0c3d
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 255469177
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ff8c3d00c0cfc03c7c32
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 447469177
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0fcf2f0cbf32ffc80f130f4cfc00c03303ff0f3d
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 639469177
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c30ffbcf2ffc8003f0c8c3d3cf4ffc00c0cfc03c7f32
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 767469177
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc320ff80f100c0cfc3ff0c3d
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 1279469177
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f0c83fe03c403033f0c3d
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 1538669197
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf030c3c3003c0f130f40fc00c003c33f3c32
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 1666669197
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffc83c3fcc8f3df0cbcf203c43fc3ff00fc00c033033f0c3d
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 1858669197
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3030f0fff2fccbcf2000cf3d03c4c3d0ff003003f0cfc3ff3c32
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 2178669197
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d03c4cf1f3c70fc33f303c00c303003f3cfc
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3fcfff333cfcf30fcfc0f
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 2565869197
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3c4cf1f3c7cfc00c303033f00f1
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0e03f70fdf0c83cf
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 2569069197
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c0cfcf3f0c31
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0e03f70fdf0c83cf
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 2572269197
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f0cf000c00f0c3c3cf0
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f7ff10fc73f13fc4c3d
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1424tll c1424tlr
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccef038cce0f3f00ec0cbc32fff43fdcff4ffd00c8c0e
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 2588269197
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0383cf0038032f0c8c0e03f43f130f4cfc00c00f003c4cfd
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 2591469197
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f1c3c403100c0cfcf3f0c31
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c00fc3f7c32303b00f
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 2597869197
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7cfc00c3c3033f00f1
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fc3ef3f7c3230f83cf
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 2601069197
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fb0fdf0c83cf30f40f1c3c7cfc00c0cfcf0c40fd
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 2604269197
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3230f8c3d00c0cfc03c40fd
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 2617069197
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3230f8c3d00c0cfc03c40fd
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 2620269197
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd03c43f100c03f033f0c3d
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 3852269197
noncomputable def c1432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f0cf000c00f0c3c3cf0
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7ff10fc73f13fc4c3d
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1432tll c1432tlr
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccec338cce0f3fc0e003b00ec0c8ffdfff4032f0c80ce
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1432t⟩
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tll.values = true := by
  decide +kernel
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tlr.values = true := by
  decide +kernel
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 3861869197
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383cfffcbf32f3c80ce3cf40f130f4cfc00c03303ff3c32
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 3865069197
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c0cfcf3f0f31
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3c0ce30f7c3df0cb0ce
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 3868269197
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320cc8ffd3cf4cfd00c80f10fc4cfc00c00f03ff0c3d
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383cf033bcce0f3bc0e3c3800ef3cbff2303bf0e
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 3877869197
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc3c4c3d03f4cfcf3f3c3000c0c3030f00f1
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c0fec3f8c3ef0c803ef0f80cf
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 3881069197
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cff0c80fe03c403033f0c3d
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 3884269197
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e03f8c3d00c0cfc03c7c32
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 3887469197
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd30f43fdcff7cfc03c7cf000c0cf033f30f1
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f0f3f3cf33fbcfef0c80fec3f8c0f
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 3893869197
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3fefff80fef0cbc3ef3f8cfd0fc4c3d3ff00300fc0cfc03c4ffd
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 3897069197
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc32f0f80fe0fc4c3d00c0cfc03c4cfd
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 3900269197
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f4cfd3ff40f100c03f033f03f1
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffefffbcfef0f80fe33f83fe
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 5186669197
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033cc3d00c0cfc03c7c32
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 5250669197
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f1c3c403100c0cfcf3f0c31
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf000c00f033c3cf
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 5506669197
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033cc3d00c0cfc03c7c32
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 5570669197
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100c0cfcf3f3031
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff0c8003003f0cf
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 5890669197
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f1c3c4c3100c0cfcf3f3c31
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 6210669197
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033cc3d00c0cfc03c7c32
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 7682669197
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc83cff0cbf32f3c80f130f4cfc00c03303ff0f3d
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 8969069197
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc7f03103cc4ff31f00c73031000c030fccc3f0f031
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3c0cbf00e00f3cf0fd0cfc7f3f10c0f7f0fd
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 8972269197
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f4f0fd0cfc4f3f1fcfc430fc03cc4f0f0000c3c0f0fc3c000f1
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce00f3fc00efc038f0cec00cbc0320cff4f3fdfcff4f032
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 8988269197
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f403f10cfc40f31000c000f00c3f000f1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cf00efc038000e3c3f400323c0c8300e
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 8991469197
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f00f3cf0fd3c0cbf00e003c433f1000c030fc03cc4303d
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 8997869197
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f803cf3c3f7f0fd3c0c800f10cfc430fc000c3f03003cc4303d
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 9001069197
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e00f3c303d3c3f4f03203cc400f1000c030fcfc0c433f1
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 9004269197
noncomputable def c1456tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb5cd8538536c2d73400076570d5cd0001d95c15f2e14e14db000051d98533c0000000000c0000050001d3240001614e14cf057cb0001d95c
noncomputable def c1456tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1401d37d04000085340501000140000243400000000c50115f2c76614db0b5cd1d98536c3573476614db000001d340501
noncomputable def c1456tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 235078680073068) c1456tlll c1456tllr
noncomputable def c1456tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x15f2c765c6d74b5cd85371b5d3573614dc6d74015f1d984b4d0001598537d04015f0001cb4d0057e14e12d3457cb85371b5d
noncomputable def c1456tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2d73400005c7973570000070215f2c00005c7801490000070235734765c6d74000585350f7d0001476543df5f2d700000702
noncomputable def c1456tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 199892569365341) c1456tlrl c1456tlrr
noncomputable def c1456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22784827201) c1456tll c1456tlr
noncomputable def c1456trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x173570001cd660053d98538548014f007661527cb5c0007359973571d984d4e7cb5e14e13539735785384d4e7cb5c76613538014f4e14e152
noncomputable def c1456trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3573538535e1857cb4e14d7862d73538535e19f2db007661725cd6d385385c9f2db6614e1725cd6d985385c9735b00766172
noncomputable def c1456trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548498698461554) c1456trll c1456trlr
noncomputable def c1456trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x19853405c00000074d017000013853405cb5cd007657862d73598535e18d5cd6614d78615f2c01d95e18d5cd00765786
noncomputable def c1456trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cd5c01d970dd73576614dc377cb5c01d970dd73574e14dc370057d985350bc015f0076542f7cb5d385370ddf2d76614dc37
noncomputable def c1456trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1508843508783) c1456trrl c1456trrr
noncomputable def c1456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96531102619526) c1456trl c1456trr
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 235076445017886) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x1d98614e10076598534e14c01d30001c0000), (unpackWindows 8 3 6 0x57d73577cb5cd5cd2d73457cb000140000), c1456t⟩
theorem c1456tlll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlll.values = true := by
  decide +kernel
theorem c1456tllr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tllr.values = true := by
  decide +kernel
theorem c1456tll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 235078680073068) c1456tlll c1456tllr (by decide +kernel) c1456tlll_closed c1456tllr_closed
theorem c1456tlrl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlrl.values = true := by
  decide +kernel
theorem c1456tlrr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlrr.values = true := by
  decide +kernel
theorem c1456tlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 199892569365341) c1456tlrl c1456tlrr (by decide +kernel) c1456tlrl_closed c1456tlrr_closed
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22784827201) c1456tll c1456tlr (by decide +kernel) c1456tll_closed c1456tlr_closed
theorem c1456trll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trll.values = true := by
  decide +kernel
theorem c1456trlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trlr.values = true := by
  decide +kernel
theorem c1456trl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548498698461554) c1456trll c1456trlr (by decide +kernel) c1456trll_closed c1456trlr_closed
theorem c1456trrl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trrl.values = true := by
  decide +kernel
theorem c1456trrr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trrr.values = true := by
  decide +kernel
theorem c1456trr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1508843508783) c1456trrl c1456trrr (by decide +kernel) c1456trrl_closed c1456trrr_closed
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96531102619526) c1456trl c1456trr (by decide +kernel) c1456trl_closed c1456trr_closed
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 235076445017886) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 9017069197
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf0fd3c0cbf03e003c433f1000c030fc03cc4303d
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 9020269197
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fd0fff4f0fd0ffc4303d0cff400f10cfc430fc000c00ff003cc40ff1
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffe00f3c3ffefcff80ffe3fffbf0fe0cffbf03e3c0c80ff23c3f8f3fe
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 9023469197
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fd3cff4333d0ffc4303d0fcf40f31003c433fc000c030fc0fff033f1
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cfffff8f0cf3cf3ff03efc3f8f3f23c0c8f0f23ffcbf3fe
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 10249069197
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30e32815c0a0000a066b800002810000000ca04a528000281000000006000003d87180000a001de920528000281
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bd85e135800081e015277b20780548000382000af61d234a9800ef9b14c26001d6f40001dec382
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089805) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xef3bd8f61c0038000), (unpackWindows 10 3 5 0x1309cd702a6109ac054ae05814a52940028000), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089805) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 10252269197
noncomputable def c1461tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca073350007bd05518001ef400549e3bbd09e52001ef429948007bd00000000060000045c7180000a001e290b350007bd0
noncomputable def c1461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x299980f7ca9000b1dde69405980f7ca99e6603df2a733c80f79a5000a0001234002c5c748d2cf203de69554c80f79a5
noncomputable def c1461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59650689) c1461tll c1461tlr
noncomputable def c1461trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa652000287a8ca0000382000078b8e0a7948000a1e01520000e0b29a00003822cf2001d37733c80074dd5532001d3766aa0000382
noncomputable def c1461trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1717a666001d5780599e3b55e2cd403c69ba6aa0007646551800028780549e2ea1e2a6803c76ea799800755e
noncomputable def c1461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518920395294) c1461trl c1461trr
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656975158449) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1d80f13c5d171c0038000), (unpackWindows 15 3 5 0xaa6733c96799aa94cce79980b3551999a8b3553299e5202a40028000), c1461t⟩
theorem c1461tll_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tll.values = true := by
  decide +kernel
theorem c1461tlr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tlr.values = true := by
  decide +kernel
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59650689) c1461tll c1461tlr (by decide +kernel) c1461tll_closed c1461tlr_closed
theorem c1461trl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461trl.values = true := by
  decide +kernel
theorem c1461trr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461trr.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518920395294) c1461trl c1461trr (by decide +kernel) c1461trl_closed c1461trr_closed
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656975158449) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 10261869197
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33f40f10fc4c3d3cf0cfc00c00f030f0ffc
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ff0ef33bfcef3cbff2f0c8332fccbc0e
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 10265069197
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3ff00f100c00f033f03f1
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc3bcceff3bff20ccbf32f3cbc0e
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 10268269197
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc323cf4cfd3ff40f10fc4cfc00c00f03ff0c3d
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0f3cf0efc3bcce0038c0efccbcf2ffcbc0e
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 10277869197
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0ff0ffc3c3c03c0cf000c3c30fcc3cf0
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f4f3d33f40f1f3f0ffcfff03f1
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff2f0f833e0ccbf323ff7ffdf0cbcf2
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 10281069197
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc7cfc00c00f033f0ffc
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7ff1f3c43f13fc4c3d
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1466tll c1466tlr
noncomputable def c1466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbf32f3cbc32f3f4ffdfff4332
noncomputable def c1466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fcfe0cf8f3efcfbffe
noncomputable def c1466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1466trl c1466trr
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466trl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trl.values = true := by
  decide +kernel
theorem c1466trr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trr.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1466trl c1466trr (by decide +kernel) c1466trl_closed c1466trr_closed
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 10293869197
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3ff00f100c00f033f03f1
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffcfbcfefffbff20ccbf32f3cbc3e
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 10297069197
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3ff00f100c00f033f03f1
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffcfbcfefffbff20ccbf32f3cbc3e
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 10300269197
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7c3230f4f3d33f4ffc03c43f000c00f033f03f1
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83cff3f83fe3ffbc3efcf83f2fccbcf2ffc8cfe
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 11906669197
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3cffccbcf2ffc8c3d3cf4ffc00c0cfc03c7c32
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 12610669197
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3cffccbcf2ffc8c3d3cf4ffc00c0cfc03c7c32
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 14082669197
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c83ff03c403033f0c3d
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 15365869197
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3233f7cfdf038c3d33c7cf1f3f0030c0c0cfc03c7c3d
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 15369069197
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c0cfcf3f0c31
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc0e33f7cfdf0c83ff
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 15372269197
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdffc4c3dcfc70f10fc4ff1f3f3cf033f30f000c00f033c00f1
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff33bc0e33383fff0c8032c0c8ffd0ff73fdfff700e
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 15381869197
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc32f0380ff03c4c3d00c0c3c33f0cfd
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 15385069197
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f038c3d00c0cfc03c4cfd
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 15388269197
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e0ffc00e00cbc3230383f130f4cfc00c00f003c4cfd
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 15391469197
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc32f03bc3f33f40f130f7cfc00c0cfcf0c7cfd
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 15397869197
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320ffc0f130f4cfc00c3c30f3f0cfd
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 15401069197
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320ffc0f130f7cfc00c0cfcf0c4cfd
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 15404269197
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0cbc3e0ffcc3d33f7cfc00c0cfc03c7cfd
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 15413869197
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0f8c3d00c0cfc03c4cfd
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 15417069197
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0f8c3d00c0cfc03c4cfd
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 15420269197
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f033f03f1
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffefffbcfe0fcbc3e33f83fe
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 15423469197
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc32f0fbcff33f4c3df0f7cfc00c0cfc03c7cfd
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 16652269197
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdffc4c3dcfc70f10fc4ff1f3f3cf033f30f000c00f033c00f1
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff33bc0e33383fff0c8032c0c8ffd0ff73fdfff700e
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 16668269197
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fcc8ffd3cf4cfd00c80f10fc4cfc00c00f03ff0c3d
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383ff333bcce3f3830e3c38c0effc800ef03bf0e
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 16677869197
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c4c3d33f4cfc00c3c30f0f3cfc
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 16681069197
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffcc3df0f7cfc00c0cfc03c7c32
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 16684269197
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffcc3df0cbcfc00c0cfc03c7c3e
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 16687469197
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fbc3f0ffcc3df0cbcfc00c0cfc03c4cfe
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 16697069197
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3233f8c3d00c0cfc03c43fd
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 16700269197
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f033f03f1
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffefffbcfe0fcbc3e33f83fe
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 16703469197
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0c8cfe03c403033f0c3d
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 17986669197
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cf1f3c7cfc00c303033f00f1
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cbc03f0ffcff
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 18050669197
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f1c3c703100c0cfcf3f0c31
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163
