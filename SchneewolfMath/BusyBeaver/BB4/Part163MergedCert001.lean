import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c1498M : Machine 4 := unpackMachine4 18306669197
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f130f4cfc00c0c3cf0f3cfc
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 18370669197
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c8c3df0f7cfc00c0cfc03c7c03
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 18690669197
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c80f130f7cfc00c0cfcf0c7c33
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 18754669197
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3df0cbcfc00c0cfc03c7c33
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 18946669197
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3df0cbcfc00c0cfc03c7c33
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 20489069197
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3bda5d325800081e015203be4d8a9900075bd000a00012340029ded48d01520000e0800000032815c0a0000a064b80000281294a0000a040000000180000077b460000280077a4814a0000a040003da3281
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1de77b40038000), (unpackWindows 9 3 5 0x153292e0992c054ae05814a52940028000), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 20492269197
noncomputable def c1504tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc400f1c03c430fc3ffc3fff0cc3f30ff0fc3c00ff0f03c00030003c300f03c3c3cff0
noncomputable def c1504tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fd0cff733fdcc3f4303d0c3f7f0fd3ffc70ff1f3fc7f3f1f0fc4f3f103fc7fff1
noncomputable def c1504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1504tll c1504tlr
noncomputable def c1504trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cefc03800cef0038000ec0038f00ef00c80032c00c8fffd0fff73ffdffff4f032
noncomputable def c1504trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ff00fff03ff3ff3b0fcef3f3bffcefcf3bc3ce3cf3803ce3c33bf0cec0f380fce
noncomputable def c1504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1504trl c1504trr
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1504t⟩
theorem c1504tll_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tll.values = true := by
  decide +kernel
theorem c1504tlr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tlr.values = true := by
  decide +kernel
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1504tll c1504tlr (by decide +kernel) c1504tll_closed c1504tlr_closed
theorem c1504trl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504trl.values = true := by
  decide +kernel
theorem c1504trr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504trr.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1504trl c1504trr (by decide +kernel) c1504trl_closed c1504trr_closed
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 20495469197
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff400f103fc4303d03fc0fff0000c0f0f03cfc030fc
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff03fc03fff0ffcffce3c0c8f0ce3cf3bc03f
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 20501869197
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33f40f10fc4c3d3cf0cfc00c03f030f0ffc
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcceff380ffffcbc0ef0cbf32f3cbf0e
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 20505069197
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf43f130f4ffc00c03f033f00f1
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffcceff3bff23ff7c32f3cbc0e
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 20508269197
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff403230f4f3d33f4ffc03c43f000c00f033f03f1
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0ffcf0efc3bcce0038c0efccbcf2ffcbc0e
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 20517869197
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc7f3fc0fff3fffc0c3f3f0fc000c00ff0fc0f033fc
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcf0ff00ffcf3ff3c3f8f3fe0cff43ffd3c0c8fffe
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 20521069197
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3bda5d335800089e015203be6d8a9980075bd000a00012340029ded48d01520000e0800000032815c4a0000a066b88000281294a0000a040000000180000077b460000280077a4894a0000a040003da3281
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1de77b40038000), (unpackWindows 9 3 5 0x15339ae299ac054ae25894a52940028000), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 20533869197
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83fff0f8ffdf0cbcfe30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 20537069197
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e3ff7c32f3f83f130f4cfc00c03f003c4cfd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 20540269197
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f033f03f1
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffefffbcfe0fcbc3e33f83fe
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 21772269197
noncomputable def c1514tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c4cf000c00f0c3c3cf0
noncomputable def c1514tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff4c3dcfc4ff1ffc4cfd
noncomputable def c1514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1514tll c1514tlr
noncomputable def c1514trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccef0380cec33800e00cb032f0cb00e
noncomputable def c1514trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffffce0f3b3ce3f383ff
noncomputable def c1514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1514trl c1514trr
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514tll_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tll.values = true := by
  decide +kernel
theorem c1514tlr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tlr.values = true := by
  decide +kernel
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1514tll c1514tlr (by decide +kernel) c1514tll_closed c1514tlr_closed
theorem c1514trl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514trl.values = true := by
  decide +kernel
theorem c1514trr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514trr.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1514trl c1514trr (by decide +kernel) c1514trl_closed c1514trr_closed
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 21781869197
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f4f3d33f0ffc00c0c3c3cf00f1
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcceff380ffffcbc0ef0cbf32f3cbf0e
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 21785069197
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffcceff3bff2f0cbcf2f038cfd30f4f3d03c403033f0ffc0fc4ffd
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 21788269197
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c8c3d3cf4cfd3ff00f100c00f033f03f1
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0ffcf0efc3bcce0038c0efccbcf2ffcbc0e
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 21791469197
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cbf3203f4cfd3ff43f130f4ffc00c0cfc03c4f3d
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f0ffffce00fcc3f3c3bf0effc8c0ef03bcce
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21797869197
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd0fc4c3d33f7cfcfff3c3c00c3c3033f00f1
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffcfe3ffbc3efff7c3233fbffe
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 21801069197
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff4c3df0f4cfdf0c40f100c0cfcf3f03f1
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfefff7c32f0f8ffe
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 21804269197
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd30f4cfd0ff40f100c0cfcf3f03f1
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3fffcfef0cbc3e33f8ffe
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 21813869197
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e3ff7c32f3f83f130f4ffc00c0cfc03c4cfd
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 21817069197
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83fff0cbc3ef3f8c3d33f40f100c0cfc0fc4ffd
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 21820269197
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f033f03f1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffefffbcfe0fcbc3e33f83fe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 21823469197
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff43f100c0cfc03c4c3d
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 23052269197
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d3403df2c679980f7ca9d66603df2a733c80f79a5000a0001234002c5e748da6b203de6940000003281ccd4001ef429a60007bd09e52001ef4000000001800001179c60000280078a4d652001ef400003ce3281
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c5e5e799800755ed666001d578a9a00f1d3ea69800028780549e2fa1e4d34001d91b5948000a1e000078bce0a7948000a1e9aa80000e0a9ac80074dd01520000e0b29a0000382d3280000e0b3350000a1e
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520933688541) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5f179c0038000), (unpackWindows 13 3 5 0x269aa6b399e4a9a6b339e674d333356b299e5202a40028000), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520933688541) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 23055469197
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c8f0f20c0f433fd0fff43ffc003c430fc000c00ff00cff00ff1
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fffc0ff00fffc3ff3cf38ffce03fc8fff23c33bc03f
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 23061869197
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33f40f10fc4c3d3cf0cfc00c03f030f0ffc
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffff0ef33bfce0fcbff2f0cbf32f3cbc0e
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 23065069197
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc4c3d3cf4ffc00c03f033f00f1
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffcceff3bff2f0cbcf20fcbc0e
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 23068269197
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff403230f4f3d33f4ffc03c43f000c00f033f03f1
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383ff3c3bf0ef33800e30383f2fccbcf2ffcbc0e
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 23077869197
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1fff00f130f4cfcf3f03f000c3c30f0f0ffc
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ffbc3ef0c83f2f3fbffe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 23081069197
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f43f130f7c3df3f3c3100c03f033f00f1
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0fbcfefff7c320fc83fe
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 23084269197
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3d33f4ffdf3f00f100c03f033f03f1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0f8cfef3f8ffe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 23087469197
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0320c0f433fd0fff400f1000c00ff00c3f00ff1
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc03fffcffff03f3c3f8f3fe3fffbf0ff
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 23093869197
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff3fbffe0fc8ffdf0cbc3e30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 23097069197
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83fff0fbc320fcbcfe33f43f130f4cfc00c03f003c4ffd
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 23100269197
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f033f03f1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffefffbcfe0fcbc3e33f83fe
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 24706669197
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30fffcf2f0cbf32ffc80f130f4cfc00c03303ff0f3d
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 2319628817
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f4cfdf3f40f100c0cf0f3c30f1
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0cfc0e3ff7ffdf0c8cce
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 15119628817
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3d03f70fdf3c00f100c0c3033c30f1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033f0c8c0ecff4ffdfff7c0e
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 2447628817
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff4c3d00c00f1c3c4cfd
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0cfc0ef0c8cf2f3c8cce
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 15247628817
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfdc3c4c3d00c0c3003c40fd
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033f3c8c0efff7c3233cbc0e
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 1302028997
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc32f038c3d00c0c0c03c4cfd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 2582028997
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100c0c0cf033031
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fc0e33f7cfdf0c800f
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 3862028997
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00cbc32f038c3d00c0c0c03c4cfd
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 7702028997
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc32f038c3d00c0c0c03c4cfd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 8982028997
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c038000f0c0f430fd3c0c8f031fc0c40031000c0300c0c0c400f1
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 10262028997
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00cbc32f038c3d00c0c0c03c4cfd
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 15382028997
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff03bcfdf0c803f30f7c3103c7c0c00c0c0c30c4cfd
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 20502028997
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfdf0cbc0e03c43f100c00f03030c3d
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 21782028997
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc32f038c3d00c0c0c03c4cfd
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 23062028997
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3203cbc0e0fc4c3d00c0c0c03c4cfd
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 3862029197
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0c800ef038c3d00c0c3c03c4cfd
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 7702029197
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ff0ef33bcf2f0cbf32f038cfd30f4f3d3cf00300cc0c3c03c4ffd
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 10262029197
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ff0ef33bcf20ccbf32f038ffd3cf4cfd03c403030f0f3c30f7c32
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 14102029197
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc32f038c3d00c0c3c03c4cfd
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 15382029197
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc32f038c3d00c0c3c03c4cfd
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 20502029197
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc4c3d3cf4f3c00c03f030f00f1
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3bcceff3bff2f0cbf32f3cbc0e
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 21782029197
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f7c32f0383f100c0c3c03c4c3d
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 23062029197
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd30f4f3d33f40f100c0c3c3cf03f1
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3bcceff3bff2fccbcf20fcbc0e
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 7711628977
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00cbc32f038c3d00c000c03c4cfd
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 7711629177
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc3203cbc0e0fc4c3d00c003c03c4cfd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 10655628817
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003bc0e000ccfd00c00f130f7c32
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 11295628817
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303fc32003bc0e0fc4c3d00c00f003c4cfd
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 11935628817
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff038003003ccfd00c00f130f7c32
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 12575628817
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc32f0380330fc4c3d00c00f003c4cfd
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 20511628977
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffcce30ffc0efccbcf2fc3bc3233f4ffd30f403003300f13cf4332
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 20511629177
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf4cfd3ff43f100c00fc03c4c3d
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff33bfce30ffc0ef3c83f2ffcbf0e
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 23455628817
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fc0cef03bf0ef33bf323ff7c323cf403003c4c3d33f7cf2
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 24095628817
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf4cfd3ff43f100c00f003c4c3d
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc0cef3cbc0efc3bcce
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 24735628817
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3233f4ffdf0c8c3d00c033003c4f3d
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0cc3f3cffcceffcbc0efc3bfce
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 25375628817
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c03f003c4f3d
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fccc3f3cffcceffcbc0efc3bfce
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 1071628937
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f4f0320f0f400f10c0f430fd3cf30f0cc3f330330c000c00c0c0fc30ffcc
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcffff3fc3cff333ffccffcf3fc0ccf33e3fcf8f03e3ccc8ff323f0fbfc33
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 1334028997
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfdf0cbc3e03c43f100c00f03330c3d
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 2614028997
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc32f0f8c3d00c0ccc03c4cfd
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 3894028997
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3203cbc3e0fc4c3d00c0ccc03c4cfd
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 7734028997
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4f3d33f40f100c0ccc3f30c3d
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfefffbc3efccbcf2ffcbf3e
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 9014028997
noncomputable def c1578tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbd5df779542f57bdde550bd583779542f577bde550bd5eef79542f572dde550002ee579542f560bde550bd58017954000000006000028017954000b795e550bd5caf7954
noncomputable def c1578tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e50281000a0001234bd5ef7b9642f572dee590bd5df7b9640000000ca04bd5defb9642f57bbee590bd582fb9642f57796e590bd5ee5b9642f572bee590bd5837b964
noncomputable def c1578tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 813225326948) c1578tllll c1578tlllr
noncomputable def c1578tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5edef75c9017bbbdd72405e82f75c9017b795d72405eee575c9017b2bdd724002def2ec1000bbbcbb0400282f2ec1000b797eaf4002ee5fabd000b2bcbb0405e80175c9
noncomputable def c1578tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbd5ef72cdd2f56005f374bd5cb72cdd2f57bbcb374bd58372cdd2f577dcb374bd582f2cdd2f572bcb37405eef775c9017b2ddd72405edf775c92f560003374bd5def2cdd
noncomputable def c1578tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25370785225) c1578tllrl c1578tllrr
noncomputable def c1578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671120037) c1578tlll c1578tllr
noncomputable def c1578tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbd5ee5bcdd2f560bef374bd5801bcdd2f577ddf374bd5ef77cdd2f57796f374bd5eef7cdd2f560ddf374bd5caf7cdd2f57b95f374bd582f7cdd2f577bdf374bd5cb77cdd
noncomputable def c1578tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbd5836dae52f572db6b94bd5deedae52f560bb6b94bd5caedae52f57bbb6b94bd5df7bcdd2f57bdef374bd5837bcdd2f577bef374bd5eefbcdd2f572def374bd58007ae5
noncomputable def c1578tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 813303839965) c1578tlrll c1578tlrlr
noncomputable def c1578tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abacaf7bb6eaeb7bdeedbabaee57bb6eaea005eedbabade57bb6eaea0bdeedbabc8000382016a0002e78002ee507f52f57bdb6b94002de507f501520000e0baba8000b9e
noncomputable def c1578tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3aba837bbb6eaeb2deeedbabadefbbb6eaea0beeedbabacafbbb6eaebbbeeedbaba801bbb6eaeb796eedbabadf77bb6eaea0ddeedbabacb77bb6eaebbddeedbabaee5bbb6
noncomputable def c1578tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4035909221302) c1578tlrrl c1578tlrrr
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 813325277925) c1578tlrl c1578tlrr
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 813324139741) c1578tll c1578tlr
noncomputable def c1578trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abcee576caeaf20bddb2babc80176ca015f7dcbf08057ef72fc2eaf3795db28057eef2fc2015e0dcbf08057caf2fc2eaebbdeeed805782f2fc2015f7bcbf08057cb72fc2
noncomputable def c1578trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abcdefb6caeaf3bbedb2babc82fb6caeaf3796db2babcee5b6caeaf32bedb2babcdf776caeaf3bdddb2babc83776caeaf37bddb2babceef76caeaf32dddb2babc801b6ca
noncomputable def c1578trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036408342218) c1578trlll c1578trllr
noncomputable def c1578trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abcef72ddeeaf2005f77babccb72ddeeaf3bbcb77babc8372ddeeaf37dcb77babc82f2ddeeaf32bcb77babcef7b6caeaf32dedb2babcdf7b6caeaf2000377babcdef2dde
noncomputable def c1578trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abcee5bddeeaf20bef77babc801bddeeaf37ddf77babcef77ddeeaf3796f77babceef7ddeeaf20ddf77babccaf7ddeeaf3b95f77babc82f7ddeeaf37bdf77babccb77dde
noncomputable def c1578trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036428660190) c1578trlrl c1578trlrr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036333385418) c1578trll c1578trlr
noncomputable def c1578trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abc8372deeeaf32dcb7bbabcdef2deeeaf20bcb7bbabccaf2deeeaf3bbcb7bbabcdf7bddeeaf3bdef77babc837bddeeaf37bef77babceefbddeeaf32def77babc8000dee
noncomputable def c1578trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abcef77deeeaf2006f7bbabccb77deeeaf3bbdf7bbabc8377deeeaf37ddf7bbabc82f7deeeaf32bdf7bbabcde57deeeaf3bdcb7bbabc8017deeeaf3b95f7bbabcdef7dee
noncomputable def c1578trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036429819374) c1578trrll c1578trrlr
noncomputable def c1578trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5adef2bfe016bbbcaff805a82f2bfeeaf37def7bbabcef7bdee016b2bcaffbabceefbdeeeaf20def7bbabccafbdeeeaf3b96f7bbabc82fbdeeeaf37bef7bbabccb7bdee
noncomputable def c1578trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17b7dca0bc05eef7282f017bbbca0bc05e837282f017b2dca0bc0004af2817017a0bca0bc05aef72bfe016b2dcaff805adf72bfe00000bca05c05edef282f
noncomputable def c1578trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24297024510) c1578trrrl c1578trrrr
noncomputable def c1578trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036428676590) c1578trrl c1578trrr
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036408360414) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4035892984758) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 31 3 5 0x1bdeefbdcb7b06f7bbeef7dcafb05f7b96ef2d801bdeef7dde5bb8377ddef7bde57b82f7dcaf795c00bef72bee52dc81b96ef2bde52bc81790000), (unpackWindows 4 3 5 0x17a5eac0028000), c1578t⟩
theorem c1578tllll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tllll.values = true := by
  decide +kernel
theorem c1578tlllr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlllr.values = true := by
  decide +kernel
theorem c1578tlll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 813225326948) c1578tllll c1578tlllr (by decide +kernel) c1578tllll_closed c1578tlllr_closed
theorem c1578tllrl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tllrl.values = true := by
  decide +kernel
theorem c1578tllrr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tllrr.values = true := by
  decide +kernel
theorem c1578tllr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25370785225) c1578tllrl c1578tllrr (by decide +kernel) c1578tllrl_closed c1578tllrr_closed
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671120037) c1578tlll c1578tllr (by decide +kernel) c1578tlll_closed c1578tllr_closed
theorem c1578tlrll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlrll.values = true := by
  decide +kernel
theorem c1578tlrlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlrlr.values = true := by
  decide +kernel
theorem c1578tlrl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 813303839965) c1578tlrll c1578tlrlr (by decide +kernel) c1578tlrll_closed c1578tlrlr_closed
theorem c1578tlrrl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlrrl.values = true := by
  decide +kernel
theorem c1578tlrrr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlrrr.values = true := by
  decide +kernel
theorem c1578tlrr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4035909221302) c1578tlrrl c1578tlrrr (by decide +kernel) c1578tlrrl_closed c1578tlrrr_closed
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 813325277925) c1578tlrl c1578tlrr (by decide +kernel) c1578tlrl_closed c1578tlrr_closed
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 813324139741) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trlll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trlll.values = true := by
  decide +kernel
theorem c1578trllr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trllr.values = true := by
  decide +kernel
theorem c1578trll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036408342218) c1578trlll c1578trllr (by decide +kernel) c1578trlll_closed c1578trllr_closed
theorem c1578trlrl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trlrl.values = true := by
  decide +kernel
theorem c1578trlrr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trlrr.values = true := by
  decide +kernel
theorem c1578trlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036428660190) c1578trlrl c1578trlrr (by decide +kernel) c1578trlrl_closed c1578trlrr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036333385418) c1578trll c1578trlr (by decide +kernel) c1578trll_closed c1578trlr_closed
theorem c1578trrll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trrll.values = true := by
  decide +kernel
theorem c1578trrlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trrlr.values = true := by
  decide +kernel
theorem c1578trrl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036429819374) c1578trrll c1578trrlr (by decide +kernel) c1578trrll_closed c1578trrlr_closed
theorem c1578trrrl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trrrl.values = true := by
  decide +kernel
theorem c1578trrrr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trrrr.values = true := by
  decide +kernel
theorem c1578trrr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24297024510) c1578trrrl c1578trrrr (by decide +kernel) c1578trrrl_closed c1578trrrr_closed
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036428676590) c1578trrl c1578trrr (by decide +kernel) c1578trrl_closed c1578trrr_closed
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036408360414) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4035892984758) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 10294028997
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf4cfd3ff40f100c0ccc3f30c3d
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfefffbc3efccbcf2ffcbf3e
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 15414028997
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0c8cfdf3f7c3e30f4cf1f3c7ccc00c0ccc03c7c3d
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 20534028997
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc4c3d3cf4fcc00c00f033300f1
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfbcfefffbff2f0cbf32f3cbc3e
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 21814028997
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4f3d33f40f100c0ccc3f30c3d
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcfefffbc3efccbcf2ffcbf3e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 23094028997
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd30f4f3d33f40f100c0ccc3f303f1
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfbcfefffbff2fcc80f2f3cbc3e
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 3894029197
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3fefff80fef0cbc3ef3f8cfd0fc4c3d3ff00300fc0cfc03c4ffd
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 7734029197
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd30f4f3d33f4ffc00c033033f00f1
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcfefffbc3efccbcf2ffcbf3e
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 10294029197
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf4cfd3ff40f100c0cfc3ff0c3d
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcfefffbc3efccbcf2ffcbf3e
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 14134029197
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0f8c3d00c0cfc03c4cfd
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 15414029197
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0f8c3d00c0cfc03c4cfd
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 20534029197
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83fff0f8ffdf0cbcfe30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 21814029197
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e3ff7c32f3f83f130f4ffc00c0cfc03c4cfd
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 23094029197
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83fff0fbc320fcbcfe33f43f130f4ffc00c0cfc03c4ffd
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 7743628977
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f4ffd00c8c3d00c030c03c4f3d
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333ff3ef3cbff2f0fbcfe
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 7743629177
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf4cfd3ff43f100c033c03c4c3d
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333fc3e03cbcf2ffcbf3e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 10687628817
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3233f4ffdf0c8c3d00c033003c4f3d
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80c3333ff3effcbc3e0cfbcfe
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 11327628817
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c03f003c4f3d
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 11967628817
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ff7c32fcc8f3d00c00f130f4cfd
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fffef0fbf3ef3f8003
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 12607628817
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 20543628977
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f4ffdf0c8c3d00c03cc03c4f3d
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fff3ef3cbff2f0fbcfe
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 20543629177
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f83f2f0fbffe3ff4c3d33f40f100c03fc0fc7c32
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 23487628817
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3233f4ffdf0c8c3d00c033003c4f3d
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff83c333ffcfeffcbc3efcf83fe
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 24127628817
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ffbc3ef3fbffe3ff4c3d33f40f100c03f00fc7c32
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 24767628817
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3233f4ffdf0c8c3d00c033003c4f3d
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0ccff0fffcfeffcbc3efcfbffe
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 25407628817
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f83f33ff4c3d33f40f100c03f00fc7c32
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 1030188897
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1c3c300c00c303003c00f1
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0e333bcce33f7cfdffc4c3df0f7c32
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 390188997
noncomputable def c1605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03f0c8cce000c0f100c000cc030c3d
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  decide +kernel
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 390189197
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3f33fc03c433c00c0330c0f333c
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33f380c3330fff2f0cbf32f3c8cce
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 3855788817
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4eb338200007acd4580001ce73820001339ce08000566738201520000e08ac80000382000000006000000003281000a00012360e80000382
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1403d613c0a800077560158000207d507000081f0158001eb095070007ac2000159d66a800280f59b202a003d66e80051eb3ac2
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671118886) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x567501eb3accf59d66799ce739c0038000), (unpackWindows 6 3 5 0xa82a0e015800280028000), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671118886) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 8271788817
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f333b003300c0fdf0c80f100c0c3030f4c0e
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 8911788817
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2303bf3203f7c32f3c80f130f433000c0c303cc0f3d
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f30f3fcf00fc33f0f333cf0333338fcecccf3f3
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 14607788817
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff00300ff0ce30380ce3338c3203f70fdc3c403030c00f130f7c32
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 15119788817
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333b033f0c83fdcff4c0e03f70f130f4cf000c0c3003c70fd
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 20495788817
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc323338c3d00c0cf003c43fd
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 86188897
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c8cce000c0f100c000c0c30c3d
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 598188897
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30c0c0c33f3bff23338003fcc8f3df0c80f100c030c30f7cf2
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c1615M : Machine 4 := unpackMachine4 726188897
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f10c3330c03c700c00c0c300030c0c
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc033c0ccc0e03f70fdf0c8cce
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 1238188897
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce03ccc3d00c030c03c7c32
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 86188997
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce000fff2fccbcf23338c3d3cf430c00c033003c7c32
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 214188997
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccce3f383f203cbcf2ffc833200cbc3230f40300c300f13cf7f32
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 406188997
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38003f3cbff23338f3df0c80f100c030c30f7f32
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 534188997
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33338fce0fc80f2f3cbff2f0c8f3d00c80f100c030c30f7f32
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 598188997
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38003f3cbff23338f3df0c80f100c030c30f7f32
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 726188997
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3d3cf400c00c0c303cc030c
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccce3f38c0efccbcf2ffc8f0e
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 854188997
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccce3f3bff2fccbcf2033bc323cf4c3203c40300cc030c30f4f32
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 1110188997
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38033f3cbff23338f3df0c80f100c030c30f7f32
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 1174188997
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f38033ffcbcf20fc8ccefcc8f3df0c80f100c030c30f40f2
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 1238188997
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33f3bff23338033fcc8f3df0c80f100c030c30f7cf2
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 86189097
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3030c0f333c
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f338c03330fc32f3c4c3df0f4cce
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 726189097
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf3f3c03c7c3c00c3c3030f033c
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccccef3f7c32f03bcce
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 86189197
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce030fff2fccbcf23338c3d3cf433c00c003c03c7c32
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 150189197
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c833d3cf4c3203c403d00c03300cf0c3d
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccce0f38fce3fcbff2fcc8cf2f3c80ce
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 214189197
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380c30c3bff20038ccefcc8f3df0c80f100c033c30f7cf2
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 406189197
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce030fff2fccbcf23338c3d3cf433c00c033003c7c32
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 534189197
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33338fce0fc80f2f3cbff20cc8f3df0c80f100c033c30f7f32
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 598189197
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c33f3bff23338003fcc8f3df0c80f100c033c30f7cf2
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 790189197
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380f3f3cbff23338f3df0c80f100c033c30f7f32
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 854189197
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33338fce303bcf2ffc8f0ef0c8c3d3cf433c00c003c03c7f32
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 1174189197
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03cfff2f3c83f23338f3df0c80f100c033c30f7f32
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 1238189197
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccccef3cbff23f38f3df0c80f100c033c30f7f32
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 1311788817
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7cf10fc4ff1c3c00f100c303003c0cf1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff038cce33f7cfdf0cbcce
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 2591788817
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x333830f30f403003c7c32
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 3871788817
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f2333bc3200c00f130f40f2
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 5535788817
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f3f3bff233380c3fcc8f3df0c80f100c033030f7cf2
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 6175788817
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cbc0e33f43fd3ff40f10fc43f000c0cf03fc0c3d
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c3f3cfccc0fc0cc0f3f338fceff3b0f3
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 7711788817
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0c3fcf2ffc8cce3cf7c3200c00f130f7f32
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 8991788817
noncomputable def c1645tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b80079b92de6000227400280eebb1000aecbaec400065cc28100000000600000000328100007730a04002800048d
noncomputable def c1645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbce20000e08b79d6ae8e501520000e08b7980ee8e5016f57666e40029dcc5dd000b5731774b799eae8e5
noncomputable def c1645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24593144249) c1645tll c1645tlr
noncomputable def c1645trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f38d6b5ababce2001eaeaf3880f5ababce27ad6ae80559eaecb2000a7765cb8002d5d972e015603bb2c8055d6aecb2
noncomputable def c1645trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f5ab993c05b80ee64f016e7ab993c00000ee6172de603d5d18b799eb57462de75ad5d180003b2e617
noncomputable def c1645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788529182534) c1645trl c1645trr
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119142) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15764eecd6b53d6a03d5d9756ae3d5c03b80038000), (unpackWindows 4 3 5 0x16e5bcc0028000), c1645t⟩
theorem c1645tll_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tll.values = true := by
  decide +kernel
theorem c1645tlr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tlr.values = true := by
  decide +kernel
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24593144249) c1645tll c1645tlr (by decide +kernel) c1645tll_closed c1645tlr_closed
theorem c1645trl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trl.values = true := by
  decide +kernel
theorem c1645trr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trr.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788529182534) c1645trl c1645trr (by decide +kernel) c1645trl_closed c1645trr_closed
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119142) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 10271788817
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830fffcbcf20fc8ccefcc8032f0c8c3d00c00f13cf40f2
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 11935788817
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30fffc8cce3f3bc32fcc8c3d00c00f13cf7cf2
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 12575788817
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c033003cc0ff338fcef03bf0e333bfce
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 14111788817
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc323338c3d00c0cf003c43fd
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 15391788817
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f333bcce0cfcc3df0f4cf100c00f1f3c7c32
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 17055788817
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383033338ff2ffc83ce33cbc32fcc8c3d00c00f13cf7cf2
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 17695788817
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf23ff7c32fcc8c3d3cf40f100c00f00fc4cfd
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fff3833330ffcce0f3bf0effcbc0e3338fce
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 20511788837
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd3ff4c3d03c43f13cf400c0c300f000c03300fc00cc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3f3bfce30fff0e333bff2fccbcf2f03bcce
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 20511788897
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f00330c3d
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfffce00fcc3f333bcceffcbc0efc38fce
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 20511788937
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c8c3d3cf4cfd03300f100c033003c03f1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfceff38c3ffc38ccef3cbff2f03bcce
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 20511788957
noncomputable def c1656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d3c0f430f10f3c403f1033300331000c00cf00033000f1
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccbf0323f0cbfc320c3f43cfd3f0f4f33d3fcf4f032
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c1656tll c1656tlr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc38f00e3f038f30eff3cbf3f23fccbff32fc3cbfff2
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3c3f00cfc333f3cf38ffce3c3383cce3f338303f
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1656t⟩
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  decide +kernel
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  decide +kernel
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 20511788977
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf3233f4ffdf0c83f130f40cc00c00f003c4f3d
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3f3bfce30fff0e333bff2f3c83f2f03bcce
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 20511789037
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf4cfd0fc40fc03c4c3d30f3cf0ffc3f3000c3c3003c0f3c
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfffcef338fce30ffc0efc3bcf2f0cbf32ffc8cce
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 20511789057
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f003f0c3d
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce30fc33f333bcceffcbc0efc38fce
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 20511789077
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf233f4ffdf0c83f130f40fc00c00f003c4f3d
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fff3803f30fcccef338f0e303bc0efc38fce
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 20511789097
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f003f0c3d
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce30fc33f333bcceffcbc0efc38fce
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 20511789137
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c8c3d3cf4cfd03f00f100c00f00fc03f1
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfceff38c3ffc38ccef3cbff2f03bcce
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 20511789157
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f003f0c3d
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce30fc33f333bcceffcbc0efc38fce
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 20511789177
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f003f0c3d
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfceff38c3ffc38cce0fcbff2f03bcce
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 21791788817
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0cffcf2ffc8cce3cf7c3200c00f130f7f32
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 23071788817
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0cffff2f3c83f2333bc32fcc8c3d00c00f13cf40f2
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 24735788817
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfcccef3cbff23f38f3df0c80f100c033030f7f32
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 25375788817
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff23ff7c32fcc8c3d3cf40f100c03f00fc4cfd
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f330fc33f3f3bfcefc38ccef3380f3
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 550188897
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00fc3203f8cfe03c4c3d00c0c0cf030c32
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 1062188897
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc323ff7ffd33f80f130f7cf000c0cf0f0303fd
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 3951788817
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c8c3df0f7032c3c4cf100c303003c7cf1
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe300fc0f0ffb3fec0f8cfef3f8ffe
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 4591788817
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cb03ec0cbc3233c8c3d33f40f100c3c30c3c7cfd
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33f0cfc0fcff8ffe33fbcfe0ffbffe
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 6191788817
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f03ccfefff7c32f3f8c3d0ff7cf000c0cf003c4ffd
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 7727788937
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3233f80f100c000c3030c3d
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 7727788997
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfe003cc3d00c0c0c03c7c32
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 7727789137
noncomputable def c1676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc3c3ccf0ff3c0c0f0f03c000c003f003fc03c3c
noncomputable def c1676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0320f0f433fd0fff40ff10f3f003fc003c4303d
noncomputable def c1676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1676tll c1676tlr
noncomputable def c1676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf3fe3fff8f00f3c3f83cfe3ccc8ff320c3f8fcfe
noncomputable def c1676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcffc33ffccffcf3cff0fff03cf30ffcc3fff0f
noncomputable def c1676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64527) c1676trl c1676trr
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1676t⟩
theorem c1676tll_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tll.values = true := by
  decide +kernel
theorem c1676tlr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tlr.values = true := by
  decide +kernel
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1676tll c1676tlr (by decide +kernel) c1676tll_closed c1676tlr_closed
theorem c1676trl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676trl.values = true := by
  decide +kernel
theorem c1676trr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676trr.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64527) c1676trl c1676trr (by decide +kernel) c1676trl_closed c1676trr_closed
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 7727789197
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033cffef3c8cfef03fc3230f4f3d3cf00300cc0c3c03c7f32
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 11951788817
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303fc3200c00f130f4cfe
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 20527788897
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3233fb03f03c4c3d00c0cf033303fd
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 20527788937
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c3d3cf4fcc00c030c33300f1
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcffef3cbff233fbc3f
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 20527789137
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103ff03ffc3fff003fc0cff030fc000c00ff03c3f0f3fc
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff3c0fff03ffc3fcf0fe3cff8f0320cff43ffd0c3f8fffe
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 20527789157
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233f8c3d00c0cfc03c43fd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 24751788817
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f0cbf32f3c8c3d00c033003c4f3d
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3ff83c3f0fccff
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 25391788817
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffe03fccf0fe3c0c830fe3cff8303d0cff400f1000c00ff003fc43ffd
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 246188997
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303c83f233f8c3d00c03cc03c7c32
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 438188997
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff8303f3cbff233f8f3df0c80f100c03cc30f7f32
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 566188997
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333f8ffe0fc80f2f3cbff2f0c8f3d00c80f100c03cc30f7f32
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 630188997
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0ccfef3cbff23ff8f3df0c80f100c03cc30f7f32
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 758188997
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ccc3fdf0c8cfe0f300f100c0cf03fc0c3d
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 1142188997
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff8333f3cbff233f8f3df0c80f100c03cc30f7f32
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 1206188997
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff8333ffcbcf20fc8cfefcc8f3df0c80f100c03cc30f40f2
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 1270188997
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33ffbff233f8333fcc8f3df0c80f100c03cc30f7cf2
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 118189197
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3233f80f100c00fc0ff0c3d
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 182189197
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c3f0c8c3e33f8c3d03f43fc00c00fc03c43fd
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 438189197
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0fff2fccbcf233f8c3d3cf43fc00c033003c7c32
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 566189197
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f8ffe0fc80f2f3cbff20cc8f3df0c80f100c03fc30f7f32
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 630189197
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33ffbff233f8003fcc8f3df0c80f100c03fc30f7cf2
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 886189197
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff8c3d00c03fc03c7c32
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 1206189197
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f233f8c3d00c03fc03c7c32
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 1270189197
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f0c8cfe03c40300ff0c3d
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 1343788837
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3233f80f100c000c0330c3d
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 1343788897
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe003cc3d00c00cc03c7c32
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 1343788937
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cfffcbf32f3c8cfe3cf40f130f40cc00c03300f33c32
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 1343788957
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c00ccc330f31
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ccfe30f7c3df0cbcfe
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 1343788977
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff83f203cbcf2ffc83323cf7c3203c403003303cc30f7f32
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 1343789037
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f40fc03c70f100f303c00c0c30f0c0c3c
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f0cf333c3cff0f8cfe33f7c3230f80cf
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 1343789057
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cff0c8cfe03c403003f0c3d
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 1343789097
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ff0c8cfef3f83cf
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 1343789137
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d0ff33fc03c703c03f03f000c0cf03fc30fc
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cffefff8ccff0f8cfe0ff4ffdf0cbcfe
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 1343789157
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7cf10fc4ff1c3f00f100c303c03f0cf1
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff0f8cfe33f7cfdf0cbcfe
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 1343789177
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0c83f233f80f100c00fc0ff0c3d
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 3007788817
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c3203f43fdf0c8c3d0cf40f100c033000f4f3d
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0ff8ffe0f0cf3e03fbff2f3c8ff230f8cfe
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 3647788817
noncomputable def c1713tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73ff03ffc3fff033fc3cff0000c00ff0c3fc03ff0
noncomputable def c1713tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f4fff1fffc4003df3fc43ff103fc70ff133fc73ff1
noncomputable def c1713tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1713tlll c1713tllr
noncomputable def c1713tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff4c3fdf0ff433fdf03f403fd003f700fd303f703fd
noncomputable def c1713tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffd0fff73ffd3fff4cffdfcff40ffdc3ff7cffd
noncomputable def c1713tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1713tlrl c1713tlrr
noncomputable def c1713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1713tll c1713tlr
noncomputable def c1713trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffb30fe3c3fbf0fe003fb00fe3c0c8303ecc0f830fe
noncomputable def c1713trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3ffff803f3c0fcf3ffe3cffbf3fe0fff8fffe
noncomputable def c1713trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c1713trll c1713trlr
noncomputable def c1713trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3cc3cff0f3c33cff033c03cf0033f00cf3033f03cf
noncomputable def c1713trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c1713trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c1713trrl c1713trrr
noncomputable def c1713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1713trl c1713trr
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1713t⟩
theorem c1713tlll_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tlll.values = true := by
  decide +kernel
theorem c1713tllr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tllr.values = true := by
  decide +kernel
theorem c1713tll_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1713tlll c1713tllr (by decide +kernel) c1713tlll_closed c1713tllr_closed
theorem c1713tlrl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tlrl.values = true := by
  decide +kernel
theorem c1713tlrr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tlrr.values = true := by
  decide +kernel
theorem c1713tlr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1713tlrl c1713tlrr (by decide +kernel) c1713tlrl_closed c1713tlrr_closed
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1713tll c1713tlr (by decide +kernel) c1713tll_closed c1713tlr_closed
theorem c1713trll_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trll.values = true := by
  decide +kernel
theorem c1713trlr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trlr.values = true := by
  decide +kernel
theorem c1713trl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c1713trll c1713trlr (by decide +kernel) c1713trll_closed c1713trlr_closed
theorem c1713trrl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trrl.values = true := by
  decide +kernel
theorem c1713trrr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trrr.values = true := by
  decide +kernel
theorem c1713trr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c1713trrl c1713trrr (by decide +kernel) c1713trrl_closed c1713trrr_closed
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1713trl c1713trr (by decide +kernel) c1713trl_closed c1713trr_closed
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 4287788817
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff83c333fbff203f83fefcc8f3df0c80f100c033030f7cf2
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 5247788817
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fc3200c00f130f4cfe
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 5567788817
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fc3200c00f130f4cfe
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 5887788817
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33f8033003c0fdf0c80f100c0c3030f4c3e
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 6207788817
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0c8c3d3fc7ff133f70f10fc70f000c00f003c73f1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c03333fbcfe003f0cf
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 7743788817
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83cff3cbff233f8f3df0c80f100c033030f7f32
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 9023788817
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0323c3c8f3fd0fcf4f0fd3fff43ff10c0f400f1000c00f310cfc4333d
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cfffff8f0cf3cf3c33fefcff830fe3ffcbf03efc3f83ffe
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 10303788817
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cfffcbcf20fc8cfefccbc320cc8c3d00c00f13cf40f2
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 11647788817
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c8ffd3cf4cfdf0c80f10fc40f000c03300fc0c3d
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0c0c30f333cffefff8cfef0fbf3ef3f8003
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 11967788817
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3cfffc8cfe3ffbc32fcc8c3d00c00f13cf7cf2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 12287788817
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330f3fc3233f8ffe03c4c3d00c0cf03fc03fd
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 12607788817
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff23ff7c32fcc8c3d3cf40f100c00f00fc4cfd
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3330c3cccf3ffbffefcf8cfef3f8033
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 14143788837
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffc3233f83ff03c70f100c300c3330c3d
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 14143788937
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ffffcbf32f3c8cfe3cf40f130f4ccc00c030c3f33c32
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 14143788997
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3233f833f03c4c3d00c0cf033303fd
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 14143789037
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c4c3d33f4cfc00c3c30f0f3cfc
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 14143789057
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffcc3df0f7cfc00c0cfc03c7c32
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 14143789077
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0c80f130f4cfc00c3c3cf3f3c3e
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 14143789137
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe33fc3fff0f8cfe33f4ffdf0cbcfe
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 14143789157
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3233f8c3d00c0cfc03c43fd
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 14143789197
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0c8cfe03c403033f0c3d
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 15423788817
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0c8cfdf3f4c3d00c00f1f0f7c3e
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 16703788817
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33f83ff30f403003c7c32
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 18047788817
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c3df0f4cf100c303003c7cf1
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc03f0ffcff
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 18687788817
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcfdf0c8c3d00c3c3003c4cfd
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 20543788837
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f130f40cc00c03f000303cc
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffcfef0cbc3e33fbffe
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 20543788857
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd03c43f100c03f00f30c3d
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3fff3f8ffe30fbc3e33fbffe
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 20543788897
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f00f303f1
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffef0f8cfef3f80ff
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 20543788937
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c8c3d3cf4cfd0f300f100c03300fc03f1
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffefff8cfffcf8cfef3cbff2f0fbcfe
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 20543788977
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf3233f4ffdf0c83f130f43cc00c03f003c4f3d
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ffbffe33fff3e33fbff2f3c83f2f0fbcfe
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 20543789037
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccfef3fbc32f3f4ffdf0fbffe
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 20543789057
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff8ffd30f4cfd03c40300fc03fc0fc7c32
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 20543789077
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f00ff03f1
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 20543789097
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff8ffd30f4cfd03c40300fc03fc0fc7c32
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 20543789137
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff8ffd30f4cfd03c40300fc03fc0fc7c32
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 20543789157
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff8ffd30f4cfd03c40300fc03fc0fc7c32
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 20543789177
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f00ff03f1
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffcfe0fcbc3e33fbffe
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 21823788817
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefffbc320ff4ffd30f403003c43f133f7c3e
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 23103788817
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe30f403003c7c32
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 24767788817
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffccfef3cbff23ff8f3df0c80f100c033030f7f32
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 25407788817
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffe33fbcfe0fcfc3233f4ffd0fc40300fc00f130f7c3e
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 1731148877
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c300c0cc4f31
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0c3333fc3230f7c3d00c80c3
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 1795148877
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccb00323c0c8033203c3000f1000c0c00c00c30303d
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03c303f0c30cf03fc8c0c3003c80cf200fc80cc3
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 1667148897
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3230f7c3d000f0f133c700c00c303003c7cf1
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 2499148897
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f130f7c3203303cc00c000cc0300f1
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033cccf0f3cff3c3cc3f3cfcc00f
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 1667148977
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf70cc03c4c3dc03030c00c0330003330c
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333ff3230cbc323ccbcf2
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 1731148977
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccff0c803230c80c330f40f133c700c00c000c0cc7c3d
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 1795148977
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f130f4f3d0c3330c00c000cc0330cc
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333ff32f0c83323ccbcf2
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 1859148977
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f130f4f3d0c3330c00c000cc0330cc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c3033cccff3c8003f0c8f32fcc8303
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 2435148977
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f3f0c83f20fccc3d00cb00c00c000c03c4c32
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 1667148997
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0c8003300c0f100c000cc030c3d
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 1295949137
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cccfcff7c32333b0f130f703c00c0cf003c43fd
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 1327949137
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c4cf1f3c7cf000c303033c303c
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3fbc0f333fc320ff4ffdfff4cfe
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 1539149177
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf033cccf0fc80f233c83c330f43fc03c703c00c003c03f3c32
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 1667149177
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43fccff00f1ccf00fc00c0330c0f30fc
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cf0fc8ff2fcc8cf2f3cbff2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 1795149177
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3df0cb3fc03c4c3d03f30fc00c303cccf03fc
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c30f0cccf0fc8ff2fcc8cf2f3cbff2
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 1859149177
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3df0cb3fc03c4c3d03f30fc00c303cccf03fc
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3030f0cccf3fcbff233cbcf20fc8003
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 2179149177
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cff233c83f20fccc3dcff00f1c3f0030c0f00fc0ff3c32
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 2435149177
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333c3cf33c83f20fcc0f130f40fc00c303c0ff3c32
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 1667149197
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3f33fc03c433c00c0330c0f333c
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf330cfc3333fff2f0cbf32f3c80c3
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 4876748817
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1c3fc400f13cfc3f3f0c03c7c3f00cfc303f0000c003f030fc333f0
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdccff4f3fdfcff7fff10c0f73ff1f3fc43ff13ffc433fd
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0038c0ce3c0cb000e3003bfffd000cb3ffdf3ff43ffd3fff70032
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cfc03ccc0f3f03ccf3cefcf3833ce3c33bf0ceccf3800f3
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 4879948817
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30f4cfdcfc4ff1ffc7cfd
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00cfcce0f38fcef0380cef0c800ec038cce
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cccff33c3cfc03c0cf03cf0f3003f0cf
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 4252748817
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f3230f4f3d00c033003c4032
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333f30e003b00e0c3b0ce
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 4892748817
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf2f0c803230c8f3233f4c3d3cf40f100c03f00fc4ffd
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf033cccfff3bccecf380f3fc3b30e3c3bc0ec038c0e0c3b0ce
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 3894349097
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc32c0f8cfe03c4c3d00c0cf00ff03fd
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 4284748817
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcbf3233cbcf230f4f3d00c033003c7c32
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cfc3f83fec0fb33e03fb3fe
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 4924748817
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ffdf0c8cf20fc4c3d00c03f003c4cfd
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffe0fccccff3f83fef0f80fe33f8ffe
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 5334348817
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f70f100c303003c4cf1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0c3f0c800e000f0c3
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 5507148817
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c003f0f7c32c03ccf1f3c40f100c3030c3c4c3d
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 5638348817
noncomputable def c1783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff133c7cf10fc70f003c733000c303003c30f1
noncomputable def c1783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8032c0cbc32fcf4cfd30f7c3d3cf7cfd
noncomputable def c1783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1783tll c1783tlr
noncomputable def c1783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30ff0e000c3030c3b30efccbcf2f038f0e
noncomputable def c1783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf333fccf0c3f30ff30c00fc03c0cf
noncomputable def c1783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1783trl c1783trr
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1783t⟩
theorem c1783tll_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tll.values = true := by
  decide +kernel
theorem c1783tlr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tlr.values = true := by
  decide +kernel
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1783tll c1783tlr (by decide +kernel) c1783tll_closed c1783tlr_closed
theorem c1783trl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783trl.values = true := by
  decide +kernel
theorem c1783trr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783trr.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1783trl c1783trr (by decide +kernel) c1783trl_closed c1783trr_closed
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 5654348817
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc8030e330c8fc3230cc83c3d300c800f1000c00c300c0f4f032
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f3303cc30f0c30f0cc3c300f0303c030c3cc3
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 6150348817
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1c3c00f100c303003c30f1
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c033c03cccff3f7c3230f7c3d33f7c0e
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 6172748817
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d0f0f433f103fc43ff100fc0c3f0000c0c0f0333c000f1
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c038f33200038300e000c8f0323f3f433fd3cff4fc32
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcceff33bf30e3c33bf0ceff038330e030383c0e3f038f30e
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33ccc0f30c3c30cfc03cf0cf3c30cf0333003ccc00f
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 6182348817
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c3c3003c00f1
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333fc3230f4cfdf3f7c3e
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 6204748817
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffd3c0c8303d3c3f433fd003c433f1000c0c0f003fc00ff1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c33cfffec00cc0ff33cff80ffefc0f8f0fe0cff83ffe
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c1789M : Machine 4 := unpackMachine4 6294348817
noncomputable def c1789tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x580009cca0001bcef2e8002ef3bcc201569ceeac80006f2938200009ced858055ef3bab201560000e08002800058d000b9db1634000000328100000000600000676c1800001b60ca0400024e9382
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x160000247e5690000b2700019de520c0001d274830001949d20c00067797172c24000120cb096f3bcda95a5bcef36a569273bcda03a49cef368b09273bcda03a5bcef36ad2b0000483
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2570806402266) c1789tll c1789tlr
noncomputable def c1789trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74ac002659e12b000996701609cee55e12b6779dcbb4ad9de772c0586f3b95701619de772ed2b0139dcb001d9de772dd2b0139dcb000b9dd60bc0028139dc384ac04e772dd2b6779dcb
noncomputable def c1789trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c259de6dbe5696779b6f95a404e6dbc0e90139b6f2c2404e6dbc0e96779b6f84adbcee59c0076f3b96774adbcee59e12b273b967001c9cee59dd2b273b967b4ac9cee59ed2b6f3b967
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103919216999) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119407) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bced39de77902739db3794a4e90013949ce938000), (unpackWindows 10 3 5 0x2d2b425674ad2b48b0901d2016000380028000), c1789t⟩
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tll.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlr.values = true := by
  decide +kernel
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2570806402266) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trl.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trr.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103919216999) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119407) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 7683148857
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c8ccf03c40300c30c3d
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 7939148877
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8f3df0c80f100c03300c30c3d
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3c3f3c83f2ffc80cf
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 8067148877
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf0fc80f2f3cbff2f0c8c3d3cf430c00c033003c7f32
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 8195148877
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333fff2f3c83f2030ff32f0c833230f40300c300f13cf40f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 8259148877
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333c0030fcbff20c0c0f2f0cbf3230f40300c300f13cf7cf2
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 8579148877
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fccc3d00c030c03c7c32
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 8835148877
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c83f20fccc3d00c030c03c7c32
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 8899148877
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c83f20fccc3d00c030c03c7c32
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 7747148897
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0c8003030c0f100c000c0c30c3d
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 7939148897
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0c3003cc3d00c030c03c7c32
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 8067148897
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fcf2ffc83c3f0c8c3d3cf430c00c033003c7f32
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 8131148897
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc7f0c00c030c3c30331
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0c3333fc32f3c4c3df0f40c3
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 8195148897
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fcf2ffc83c30cc8f3df0c80f100c030c30f7f32
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 8259148897
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf0c0fff2000c0c3fcc8f3df0c80f100c030c30f7cf2
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 8451148897
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccff0c80f303c40300c30c3d
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 8579148897
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13c33f0c03c430c00c000cc03330c
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc3ccc0f333fc33f0c803330cc0f3
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 8835148897
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80f30fccc3d00c030c03c7c32
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 8899148897
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f30fccc3d00c030c03c7c32
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 7683148937
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff32f3cbff230f4f3d00c030c03c7c32
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 7683148957
noncomputable def c1809tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x364e28101579cc9d70000000328100007938a0405580f275c0000000060000000f2714000126c9c500559f3275c
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb26c96e4abbe732ab5000a03c96e4abb80f2ab52aee0002a740029e4e8ad000b993a2b4abb9f32ab5
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089805) c1809tll c1809tlr
noncomputable def c1809trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x177a80f9cca01627cc9ae8058e7326ba5dea001f32977a800038201567936f24055e64dbc901520000e0805880f26ba
noncomputable def c1809trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aef9ce655cabb80f99572aee7ce655c002e64d9475deb9ce73280028007927000a793651cabb8007957
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613464050890) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951263177) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce4f9c80f9ce647cca4d900f2cc9a79340038000), (unpackWindows 4 3 5 0x2aee02ac0028000), c1809t⟩
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tll.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tlr.values = true := by
  decide +kernel
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089805) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trl.values = true := by
  decide +kernel
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809trr.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613464050890) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951263177) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 7747148977
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c300c8c3d3cf430c00c000c03c7c32
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 7811148977
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c833d3cf403203c403d00c03300c30c3d
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3fcbff2fcc8cf2f3c80c3
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 7939148977
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf030fcf2ffc800ff0c8f3d00c80f100c030c30f7f32
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 8067148977
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c300c8c3d3cf430c00c033003c7c32
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 8195148977
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c3f0c8f3d00c80f100c030c30f4332
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 8259148977
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf030cccf000fcf2ffc8303f0c8f3d00c80f100c030c30f7f32
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 8451148977
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203ccf3d00c80f100c030c30f7c32
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 8579148977
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c0f3f3cbff2303fc323cf403203c4030003030c30f7f32
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 8835148977
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfffcbcf20fc80f3f0c8f3d00c80f100c030c30f7f32
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 8899148977
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cfcf2ffc83f3f0c8f3d00c80f100c030c30f7f32
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 7747148997
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2000cc3d3cf430c00c033003c7c32
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 7811148997
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x43767a42fd4086d21ddd1000b484979400443b46c143760002e7400400f46c1021a001f7440004259281021b47d21b000000032810001484b2800000000180000003d205000043b4814021a03d21b0002800058d
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10ddbe8fa5f4376001e97d0dd9e8fa5f00107a424dc0028007a2f000b48768bc0043e9093700007a4100c0559e90eca0156fa43b29bbb80f47c201560000e09bbb80003826eef47d1f080007690403
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1159035685877) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x148761da51f401e94849f481e907d1e7a3c0038000), (unpackWindows 5 3 5 0x21bb021a00200028000), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1159035685877) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 7939148997
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf203c4c3d00c03300c30f3d
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c00f0c0c0c30f0c30f
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 8067148997
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff2000cf3df0c80f100c030c30f7f32
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 8131148997
noncomputable def c1824tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3281000057d2128640172d000f486c0172d849f486c00000943b481400000000001800000084a1218000000000f4814000053d212864
noncomputable def c1824tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xb9000f46c10000501e90ca10000587690ca10000584a1258d000003d20828100000ed208281000050000058d2e5bb00000b9d
noncomputable def c1824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2485400193) c1824tll c1824tlr
noncomputable def c1824trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xaba4250ecacb7773d2127c2cb7777d2127c2000ab000003820172d00007dd10172d84a1ddd12e5bba4250bf5cb77700000382
noncomputable def c1824trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2e5bba424fa5f000b993e909372e5bb00007a5f0000584a1da2f000008769040300000a42509170000500007a2f000b901e90937
noncomputable def c1824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32048131) c1824trl c1824trr
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 797055862465) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x84a1d943b4849f4000f47d2123d21284a128769093e9001e90a4250a424f0000700000), (unpackWindows 5 4 5 0x2e5bb000b90172d0000500000), c1824t⟩
theorem c1824tll_closed : every (GhostNGram.checkLocal c1824M c1824S 3) c1824tll.values = true := by
  decide +kernel
theorem c1824tlr_closed : every (GhostNGram.checkLocal c1824M c1824S 3) c1824tlr.values = true := by
  decide +kernel
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 3) c1824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2485400193) c1824tll c1824tlr (by decide +kernel) c1824tll_closed c1824tlr_closed
theorem c1824trl_closed : every (GhostNGram.checkLocal c1824M c1824S 3) c1824trl.values = true := by
  decide +kernel
theorem c1824trr_closed : every (GhostNGram.checkLocal c1824M c1824S 3) c1824trr.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 3) c1824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32048131) c1824trl c1824trr (by decide +kernel) c1824trl_closed c1824trr_closed
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 3) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 797055862465) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 8195148997
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf030cccfffcbf32f3c8003f0c8f3d00c80f100c030c30f4332
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 8259148997
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff2000cf3df0c80f100c030c30f7f32
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 8451148997
noncomputable def c1827tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e5a03c9d90096c9d07646e5b2741d9009680f276400012742c90096c1d07640000000060000000f271400010742c91b96c1d0764
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb7203c9ae72dcc9d06b9001203c9ae52dc80f26b94b730741ae72dcc1d06b9000a00016352dc8000a9dcb720002a752dcc9d06b9
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1827tll c1827tlr
noncomputable def c1827trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x793920c004c9d06d901560000e09b9a8000382025a001f325b968007cc96e5ae83b3040969e4ecc16e5a793b304004c1d06d9
noncomputable def c1827trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32dc80079574b72793a0df2dc9e4e8374b72001e55f2dcba0e837000a001e4bc004ba0e8374b72e83a0dc0049e4e837
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60908675) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40460414145) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ca4e841d03c9ce8380038000), (unpackWindows 7 3 5 0x196e52dcb72d025a00240028000), c1827t⟩
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tll.values = true := by
  decide +kernel
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlr.values = true := by
  decide +kernel
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trl.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trr.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60908675) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40460414145) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 8515148997
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fff2fccbcf200cfc323cf4c3203c40300cc030c30f4f32
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 8579148997
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2f0c8c3d3cf7f32fc3030c3c30c0c00c000cf0300f1
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc0ffc3fccf003fcf3ffccf3330cfc33fcccc0f
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 8771148997
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff200ccf3df0c80f100c030c30f7f32
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 8835148997
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfffcbcf20fc8033fcc8f3df0c80f100c030c30f40f2
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 8899148997
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cfff200cc3f3fcc8f3df0c80f100c030c30f7cf2
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 7683149057
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30f7c3df0c80f133c4f3c00c033cfcf3cf1
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 7683149077
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fc8cf2f3cbff2f0c8c3d3cf433c00c033003c7f32
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 7747149097
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3030c0f333c
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333fc32f3c4c3df0f4c03
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 8067149097
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccff0c8cc303c40300cf0c3d
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 8131149097
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320cf4f3df0c80f100c03300cf0c3d
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3ccc3f3c8ff2ffc8fc3
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 8259149097
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3f0fff2330c30ffcc8f3df0c80f100c033c30f7cf2
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 8451149097
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0c8cf3f3cc0f130f4f3c00c033cfcf3c3d
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 8579149097
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf33cfc32f0cfcf303c4f3cfcf3c3c00c0c3c0cf0c3d
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 8707149097
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3233cc0f100c033c0ff0c3d
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 8899149097
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf33cfcf2ffc8ff3f0c8c3d3cf433c00c033003c7f32
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 7683149157
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff32f3cbff230f4f3d00c033c03c7c32
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 7747149177
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333c3f203cbcf2ffcbc3230f4f3d0ff00300cf00fc03c7f32
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 7939149177
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3c3c3f3cbff2033ff323cf7c3203c40300cc033c30f40f2
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 8067149177
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffc80f2f3c83c3f0c8c3d3cf433c00c033003c7f32
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 8195149177
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccfffc80f2f3c80c30cc8f3df0c80f100c033c30f7f32
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 8259149177
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf000fcf2ffc8303fcc8f3df0c80f100c033c30f40f2
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 8579149177
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff203cbcf20fccf3df0c80f100c033c30f7f32
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 8835149177
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbcf20fc83f3fcc8f3df0c80f100c033c30f40f2
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 8899149177
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff203cbcf20fccf3df0c80f100c033c30f7f32
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 7747149197
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2030cc3d3cf433c00c003c03c7c32
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 7811149197
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c833d3cf4c3203c403d00c03300cf0c3d
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3fcbff2fcc8cf2f3c80c3
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 7939149197
noncomputable def c1854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf003fff2030c30ffcc8f3df0c80f100c033c30f7cf2
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1854t⟩
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  decide +kernel
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 8067149197
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2030cc3d3cf433c00c033003c7c32
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 8131149197
noncomputable def c1856tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43f3c00cc4333c000c0033000cf00f3c
noncomputable def c1856tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf4f33d0fcf4f03d033c43cf10c0f4333d
noncomputable def c1856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1856tll c1856tlr
noncomputable def c1856trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc8f3f2fcfc8fcf2fc0c8f0f2fc3cbfcf2
noncomputable def c1856trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3c0ccf0330c30cf3c33c33cf
noncomputable def c1856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c1856trl c1856trr
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1856t⟩
theorem c1856tll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tll.values = true := by
  decide +kernel
theorem c1856tlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlr.values = true := by
  decide +kernel
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1856tll c1856tlr (by decide +kernel) c1856tll_closed c1856tlr_closed
theorem c1856trl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trl.values = true := by
  decide +kernel
theorem c1856trr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trr.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c1856trl c1856trr (by decide +kernel) c1856trl_closed c1856trr_closed
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 8195149197
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2030cf3df0c80f100c033c30f4332
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 8259149197
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c0fff2000c0c3fcc8f3df0c80f100c033c30f7cf2
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 8387149197
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fff2fccbcf203ccf3d03c4c3d0cf00300cc0c3c3cf3c32
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 8451149197
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff203ccf3df0c80f100c033c30f7f32
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 8579149197
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf03cfcf2ffc8c0ff0c8c3d3cf433c00c003c03c7f32
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 8835149197
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cc3f2ffc83f3fcc8f3df0c80f100c033c30f7cf2
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 8899149197
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c0f3f3cbff20fccf3df0c80f100c033c30f7f32
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 8966348977
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf7ff133c7cf13fc4c3d
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f32fff4c32f0cbf32
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffc3bcceff38ccf
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 8966349097
noncomputable def c1865tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x6ddc8b155ef4c00002434000000738b15000140000243400001d54050100001d6d0140598d30000090d5ef91b75b85b17be40075616c66391b75b85b17bcc000003000000000000c0198cc000003006639001d585b000000000c501
noncomputable def c1865tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x56556dd8db401596db7636d0001556ea7d9598f96dba9f5d5efe5b6ea7d7400056dba9f65663e556ea7d7795ef0073ad4d0056400078d5400056dd6d941e57bc00034cc40005007559411598c01ceb5357bf955ba9f5d
noncomputable def c1865tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94983201805105) c1865tlll c1865tllr
noncomputable def c1865tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5efe5b77b5e863e571d5c37bd5efe401fb5e8795ef77ba3991663e401fb5e8598f96dded7a1e57bc7ee8e644015975bc378d1598c7ee8e6457be46dd9b5855ef9001e6d61598e46dd9b585005647570de34566377ba3991
noncomputable def c1865tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0xbd32400001c08566300000c1e0052400001c0a3e576db76fedbf95db6ddbfb634c9000007028f95d56ddbfb63e570001efedbf95c0007bfb456636ddcade58f95dd6f0def6fe5775bc37bde57bdb772b796fe5755b76fed
noncomputable def c1865tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 842600061614013) c1865tlrl c1865tlrr
noncomputable def c1865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 449580004652421) c1865tll c1865tlr
noncomputable def c1865trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x23e5f1d56ddaabe4d5b6ddee68015f1d56ddaabe4d556ddee6af9350001fb9a8e4d556ddee6a39356db77b9ae57bdd6db91db95ef1d56e4761598dd6db91d97bed0001d53a0002c000754e998ed0001d53a1598c755b91da39350001fb9a
noncomputable def c1865trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5efb5b6dd6f2800050001ce270002db6dd6f2998ed55b75bca5efb556dd6f2998ed6db75bca159ddb75b6f08567700755bc2e57ddb75b6f0afe5f75b6ddaa0057dd6db76aa3e5f75b6ddaae57dc01d56f08000b55b75bca
noncomputable def c1865trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 842634421001642) c1865trll c1865trlr
noncomputable def c1865trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x15b6ddc9fd98f96db7727f663e556ddc9fef9216db7666f0001556ddc9fd7bf955b7727fbe48556dd99bef9210001e6578e48556dd99bc00006dd6d02f5ef4c0007389c00000075502f8e4840007995e39216db7666f
noncomputable def c1865trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0xbf95dd6dbab7c015975b6eadf00564755bab7e3e571d56eadfbf95c755bab7e3e5775b6eadf66391b77ba35d98e4007ee8d75ef9001fba35c56636dd6f0b71598c01d5c2df95ef007570b7e57bdb75bc2dd7be46ddee8d7
noncomputable def c1865trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 417786194522751) c1865trrl c1865trrr
noncomputable def c1865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 449506982350375) c1865trl c1865trr
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1009278659857438) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x6ddec01fb6db7556dd6dd6dd6db1d56c01d50001c0000), (unpackWindows 13 3 6 0x17bf9663e795ef5ef9198e41598c0159bf95e3e575ef4d98d3000140000), c1865t⟩
theorem c1865tlll_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tlll.values = true := by
  decide +kernel
theorem c1865tllr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tllr.values = true := by
  decide +kernel
theorem c1865tll_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94983201805105) c1865tlll c1865tllr (by decide +kernel) c1865tlll_closed c1865tllr_closed
theorem c1865tlrl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tlrl.values = true := by
  decide +kernel
theorem c1865tlrr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tlrr.values = true := by
  decide +kernel
theorem c1865tlr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 842600061614013) c1865tlrl c1865tlrr (by decide +kernel) c1865tlrl_closed c1865tlrr_closed
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 449580004652421) c1865tll c1865tlr (by decide +kernel) c1865tll_closed c1865tlr_closed
theorem c1865trll_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trll.values = true := by
  decide +kernel
theorem c1865trlr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trlr.values = true := by
  decide +kernel
theorem c1865trl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 842634421001642) c1865trll c1865trlr (by decide +kernel) c1865trll_closed c1865trlr_closed
theorem c1865trrl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trrl.values = true := by
  decide +kernel
theorem c1865trrr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trrr.values = true := by
  decide +kernel
theorem c1865trr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 417786194522751) c1865trrl c1865trrr (by decide +kernel) c1865trrl_closed c1865trrr_closed
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 449506982350375) c1865trl c1865trr (by decide +kernel) c1865trl_closed c1865trr_closed
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1009278659857438) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 8966349177
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3d0cf4f3d30f7cf13fc7c3d03c73fc0cc703c00c3030c3f0cf1
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33ffce333c3cff038ff2ffc8cf2fff7c32f3cbcce
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 9039948817
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c31f0c7331
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf4c3df3c4ff1ffc7c3d
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fceffcbc0ef33bcf2fff7c3233c8ff2
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccfc03f0cf333c3cf
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 9679948817
noncomputable def c1868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f0c433100c0c3030c7331
noncomputable def c1868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f733d3cf7f3d30f7c3df3c4ff1ffc433d
noncomputable def c1868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1868tll c1868tlr
noncomputable def c1868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bff2303bc0e33cbcf2f3f7ffdf0c8ff2
noncomputable def c1868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc0cf00fc33fccf
noncomputable def c1868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1868trl c1868trr
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tll_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tll.values = true := by
  decide +kernel
theorem c1868tlr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tlr.values = true := by
  decide +kernel
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1868tll c1868tlr (by decide +kernel) c1868tll_closed c1868tlr_closed
theorem c1868trl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trl.values = true := by
  decide +kernel
theorem c1868trr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trr.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1868trl c1868trr (by decide +kernel) c1868trl_closed c1868trr_closed
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 8982348997
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c43313c33f0c00c0c0cf030031
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3dffc403d33c7cf13fc4c3d
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0efc3bcf23fcbff23ccbf32fff4c32f0c8cf2
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03c0cfff3800f303cccf
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 8982349197
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7f3df3f433d30f7c3d3cf4cf10cc40f13cf003030f3c3cfcf0ff1
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333ffce033fccffc3bff2f03bcf2fcc8cf23fcbcce
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 9372748817
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc8032f0cbcfd3cf7f3dfff7c3d3fc4c3d03c40300cc033133c433d
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccfff380c3f33ff0ef038f0e003bcf23fcbff2303bcce
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 10012748817
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0fc4ff130f40f100c03f00cc4cf1
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffd00cbcfd3cf7f3d33f4ffd
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef03bff233cbcf23fc800e
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff33bfce03cfccf
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 8998348817
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c03cf0c3cbf0fd3c0cbf03e00cf433f10c0f40f31000c3f030003c4f0fd
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 9071948817
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7ffd3cf7c3d0cf7f3d3fc4cf1f3c433100c303003c4c3d
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cffffbc3ef3f8ff233cbcf2ffcbc03
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 9711948817
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7ffdfcf433d3cf4cfd30f4cf13fc433100c3c3003c7c3d
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cffffbc3ef3f8ff233cbcf2ffcbc33
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 9014348997
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c43313f33fcc00c0cccf330031
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3dffc403d33c7cf13fc4c3d
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1876tll c1876tlr
noncomputable def c1876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3efcfbcf23fcbff23ccbf32fff4c32f0c8cf2
noncomputable def c1876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffc3c0cffff830f3c3cccf
noncomputable def c1876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1876trl c1876trr
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876trl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876trl.values = true := by
  decide +kernel
theorem c1876trr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876trr.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1876trl c1876trr (by decide +kernel) c1876trl_closed c1876trr_closed
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 9014349197
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3df0f4ff130f433d03c7ffc0cc7cfc00c0cfc3ff0cf1
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fffe333c3cff0f8ff2ffc8cf2fff7c32f3cbcfe
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 9404748817
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cbc32fccbcfd3cf7f3dfff7c3d3fc4c3d03c40300cc033133c433d
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccffff83c3f33c3fe33fbcfef0f83f23fcbff2fcf8ffe
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 10044748817
noncomputable def c1879tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43f13fc40f100c03f00cc4cf1
noncomputable def c1879tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff4cfd0cf4f3dfcf7cfd
noncomputable def c1879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1879tll c1879tlr
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccffff83f3f33c3fe33fbcfeffcbcf20fc8ff2f0f8ffe
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1879t⟩
theorem c1879tll_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tll.values = true := by
  decide +kernel
theorem c1879tlr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tlr.values = true := by
  decide +kernel
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1879tll c1879tlr (by decide +kernel) c1879tll_closed c1879tlr_closed
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 10246348817
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1c3c00f100c303003c0cf1
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0efc38ccff0cbc0ef0f4cfdf3f430e
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 10249548817
noncomputable def c1881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc38ccf30f403003c7c32
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1881t⟩
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  decide +kernel
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 10636748817
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccfffcbcf20fc830efcc8f3df0c80f100c033030f40f2
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 11276748817
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff1c03c40ff1fffc3cff03ffc000f103fc0f3f0fcfc303f0000c003f0f0fc30ff0
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c800f2000c8fffdffff700320fff733fdfcff4303d3ffc7fff10cff73ffd
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f3bc3cefc33bc0ce3c33803ce0033b030ef0c3bc00e0003b000e00c3b00ce
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cfc0fcfc0f300fcfc3f3003ccffcefff3b0fcefcf380fcef3f3b00f3
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 10639948817
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fff20c383c3fcc8f3df0c80f100c033030f7cf2
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 11279948817
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33f40f10fc4c3d0fc0ff000c0cf0f3c3ff0
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bf32f3cbff2f0c83323ff7ffd30c8f32
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf033cccc0f3f338fce3c3bf0e333bfce
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccfcf3cfcf033f0cfcfcf00fcc3cccf
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 10262348817
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf2ffc830e3cf7c3200c00f130f7f32
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 10265548817
noncomputable def c1887tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598007bb92cee000227400280ee9b1000aeaba6c400055cc28100000000600000000328100007730a04002800048d
noncomputable def c1887tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9de20000e08b3be72e8d501520000e08b3b80ee8d501679756ee40029dcc5cd000b9731734b3b9f2e8d5
noncomputable def c1887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24056257465) c1887tll c1887tlr
noncomputable def c1887trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5980ee65e9de203e72ea7789f39cba9de39ce72e8055e72eab20000eab985805580eeab201567cbaaca7788007cba
noncomputable def c1887trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cef9ce5d1cb3b80f97472cee7ce5d1c002e5d572f01679cb99780028007727000a7755cbcb3b8007747
noncomputable def c1887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24057669214) c1887trl c1887trr
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 976406) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce4f9c80f9cbaa77573971f2e755c03b80038000), (unpackWindows 4 3 5 0x2cee02cc0028000), c1887t⟩
theorem c1887tll_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tll.values = true := by
  decide +kernel
theorem c1887tlr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tlr.values = true := by
  decide +kernel
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24056257465) c1887tll c1887tlr (by decide +kernel) c1887tll_closed c1887tlr_closed
theorem c1887trl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887trl.values = true := by
  decide +kernel
theorem c1887trr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887trr.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24057669214) c1887trl c1887trr (by decide +kernel) c1887trl_closed c1887trr_closed
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 976406) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 10652748817
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80c3f0c8f3d00c80f100c033030f7f32
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 11292748817
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf23ff4032f0c8c3d3cf40f100c03f00fc4cfd
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcceff380f30c38f0e0038c0ef03bf0e
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 10335948817
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30ef3cbff2000cf3df0c80f100c033030f7f32
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 10655948817
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc830e000fc32fcc8c3d00c00f13cf7cf2
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 11295948817
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c033303cf0ffc3bcce003bc0e0c3bfce
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 10278348837
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cf1f3c4c3df3c3c0c00c303033c00f1
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccf0cf8f3e3ff7ffdf0cbf3e
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 10278348857
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0ff7c3103c70f1f03303100c0cf0f3c0c31
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e33fbcfe0cfb33e3ff7ffdf0c8f3e
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 10278348937
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ccf0ff7c320cfbc0c03c400c00c0cf03030c3d
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 10278348957
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc320cf8cfe03c4c3d00c0cf0f0303fd
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 10278348977
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4c3d33f7cfdf3c3c0c00c3c3033c00f1
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccf0cf8f3ef0c8c3ef0fbf3e
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 10278348997
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd30f40fdf3f7cf0f033c3000c0c3033c00f1
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33fbcfef03c33e3cf8c3ef0c803ef0fbf3e
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 10278349037
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d33f7cfdf3c3c3c00c3c3033c00f1
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccf0cf8f3efff7c32f0fbf3e
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 10278349057
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4c3d0ff7c3c00c0cf0f3c3c31
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333ff3ef0c833e3cf8cfe
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 10278349077
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d0ff7c3c00c0cf0f3c00f1
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333ff3ef0c833e3cf8cfe
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 10278349137
noncomputable def c1902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f40f10fc4ffcf3f03fcfff3c3c3fc3ff0f3c0030f0c0cf00fc0cfc
noncomputable def c1902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffff8ccff3fbf3e33f8ffe0cfbc32f0f8ffdf3f43fdfff4f3e
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1902t⟩
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  decide +kernel
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 10278349157
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d33f7cfdf3c3c3c00c3c3033c00f1
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccf0cf8f3efff7c32f0fbf3e
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 10278349177
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc320cf8cfe03c4c3d00c0cf0f0f03fd
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 10278349197
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc320cf8cfe03c4c3d00c0cf0f0f03fd
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 10281548817
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0cf8f3efcf8c3df0f4cf100c00f1f3c7c32
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 10668748817
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc8c3d00c033003c4f3d
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c33ef3c8ff2ffc80c3
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 11308748817
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c83323ff7c32fcc8c3d3cf40f100c03f00fc4cfd
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf03ccccf0f3ff3ef3f833effcbc3e3cfbffe
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 10294348837
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc300cc003300c0c30cf0f3c00f000c0330c3c03f0
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc4fccff303cc3333ccccf300f1
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcbc3ef0cbf32f3cb3fd3ff7cfd3cf4cfd0ff7ffd
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf33fbcfeccf8f3efcf8ffe
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c1910M : Machine 4 := unpackMachine4 10294348877
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30ccc0f303f000c00f033c0ff0
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8ffdf0c8cfd0fc4c3d3cf43fd
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1910tll c1910tlr
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fffe333f3fef3f83fe3ffb0fefcf80fe0cfbff2c0fbc3eccf8cfe
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 10294348937
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d3330fcc00c00f00c300f1
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcfefff8ccff0f833efccbcf2ffcbf3e
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 10294348977
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3f300f100c00f033303f1
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcfefff8ccff0f833efccbcf2ffcbf3e
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 10294349037
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc4ffc03f0cfcf3f3ffc
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efccbcf2ffcbffd33f7cfd3ff7c32
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe3cfbf3ef3f8ccf
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 10294349057
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdfcf4cfdf0f43f130f4f3dfff3cfc3ff00fc00c00f033f00f1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffffbf3ef3f8ccf0cfbff2f0fbf32fff7c32f3c8f3e
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 10294349077
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3ff00f100c00f033f03f1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcfefff8ccff0f833efccbcf2ffcbf3e
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 10294349097
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf23ff4f3d33f7c320fc4ffc03c40fc00c00f033f0c3d
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccffffbf3ef3f833e30fbc3e3cf8c0f
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 10294349137
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33f40f10fc4c3d33f03fc00c00f00fc0ffc
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff3ef3fbffeffcbc3ef0cbf32f3c833e
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 10294349157
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd30f4f3d33f4ffc03c4cfc00c00f00ff03f1
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3f8ffefff833efcfbff2fccbcf2f0f8cfe
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 10294349177
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d33f0ffc00c00f00fc00f1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcfe0ffbffef0f833efccbcf2ffcbf3e
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 10297548817
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf2ffc833e3cf7c3200c00f130f7f32
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 10684748817
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0cfbcf2ffc83c3fcc8f3df0c80f100c033030f40f2
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 11324748817
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf23ff7c32fcc8c3d3cf40f100c03f00fc4cfd
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3ffbffe0fcccfef3f833effcbc3efcf83fe
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 10687948817
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c33ef3cbff2030cf3df0c80f100c033030f7f32
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 11327948817
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c03f003c4f3d
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 11587148817
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c003f3cbff20c3cf3df0c80f100c033030f7f32
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 11651148817
noncomputable def c1926tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12a9dccab1ad6ae632ac40091dccab104aae632ac6b5ab18cab10024e632ac655ab98cab104aac632ac6b5a800089d0024c632ac4002800058d000000006000000003281456a000227655ab18cab1
noncomputable def c1926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800772f0000c63248c000398c9230000773100c0558000382ad620000e0800000ee617956a001eae6b5a80eeab1022a001eae412a80eeab1ad6a7732ac400400eeab1956a03baac6b5a8007ab9
noncomputable def c1926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566945295025) c1926tll c1926tlr
noncomputable def c1926trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12ab98c6570024e63195c08ab98c657ad6ac63195d15ab18c657956ac63195c004398c657022ac63195c004318c6570024c63195c000318c94b956a001dd1eb5a80077470000e63252c12ab18c657
noncomputable def c1926trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x956a03b995eb5a80ee65704aa03b995eb5a9dcc657022a03b995d15a80ee657456a773195c08a9dcc65704aa773195c0041dcc657956ae63195eb5ab98c6570024773195e55a9dcc657
noncomputable def c1926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192584857175) c1926trl c1926trr
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192524543815) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x771dcc7318c6300038000), (unpackWindows 9 3 5 0x56b5956a8ad412a8115002400200028000), c1926t⟩
theorem c1926tll_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tll.values = true := by
  decide +kernel
theorem c1926tlr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tlr.values = true := by
  decide +kernel
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566945295025) c1926tll c1926tlr (by decide +kernel) c1926tll_closed c1926tlr_closed
theorem c1926trl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trl.values = true := by
  decide +kernel
theorem c1926trr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trr.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192584857175) c1926trl c1926trr (by decide +kernel) c1926trl_closed c1926trr_closed
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192524543815) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 11718348817
noncomputable def c1927tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14865ccbb89ae07766ee26b831ccbb80520c732ee26b865ccbb80520001eee26b81dccbb8000000006026b800001809ae0001eee01481dccbb8
noncomputable def c1927tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173580f79c1a4d603de7066b9800058d5cd6000e70693580039c105219766ee000000032819ae0c766ee014831d9bb89ae19766ee0002800058d
noncomputable def c1927tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88078130104) c1927tlll c1927tllr
noncomputable def c1927tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1499dcc5dd9ae6c7317766b980075dd0526001d7766b99dcc5dd5cd6ecde706935bb379c15cd6e65e706935b9979c10028e65e70400a3b379c1
noncomputable def c1927tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173580003825cd6000207a6b9e5d95dd052797657740558000382052677657766b9b1d95dd9ae79731774149e5cc5dd9ae67765774149b1d95dd
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88501700061) c1927tlrl c1927tlrr
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685368769) c1927tll c1927tlr
noncomputable def c1927trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173580ee866a4d603ba199735bb2ecb2a4d6ecbb2c800a3b2ecb25cd6e63b2ca935b98ecb2001003bb2c973580eecb2a4d603bb2c800a398ecb2
noncomputable def c1927trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800772f9ae6001dcbc0001dcc403000003b985c0001dd9a235cd6ecba19a935bb2e8665cd6e63a19a935b98e8660028e63a19800a3b2e866
noncomputable def c1927trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685331558) c1927trll c1927trlr
noncomputable def c1927trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b9e5d972f05279765cbc1499dd972f9ae6c765cbc149b1d972f9ae79731cbc149e5cc72f05267731cbe6b9b1cc72f0526c731cbe6b99dd972f
noncomputable def c1927trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31d9a530001976694c00a3b2e64f0000c73294c00065cca530028e63993d735bb2e64fa4d603b993d735b98e64fa4d6e63993e935bb2e64f
noncomputable def c1927trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594910238287) c1927trrl c1927trrr
noncomputable def c1927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661166139183) c1927trl c1927trr
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2831859845150) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x197658ec9dd9765ce63807765cc639877300038000), (unpackWindows 7 3 5 0x50149cd73a4d6b9ac0028000), c1927t⟩
theorem c1927tlll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlll.values = true := by
  decide +kernel
theorem c1927tllr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tllr.values = true := by
  decide +kernel
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88078130104) c1927tlll c1927tllr (by decide +kernel) c1927tlll_closed c1927tllr_closed
theorem c1927tlrl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlrl.values = true := by
  decide +kernel
theorem c1927tlrr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlrr.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88501700061) c1927tlrl c1927tlrr (by decide +kernel) c1927tlrl_closed c1927tlrr_closed
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685368769) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927trll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trll.values = true := by
  decide +kernel
theorem c1927trlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trlr.values = true := by
  decide +kernel
theorem c1927trl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685331558) c1927trll c1927trlr (by decide +kernel) c1927trll_closed c1927trlr_closed
theorem c1927trrl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trrl.values = true := by
  decide +kernel
theorem c1927trrr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trrr.values = true := by
  decide +kernel
theorem c1927trr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594910238287) c1927trrl c1927trrr (by decide +kernel) c1927trrl_closed c1927trrr_closed
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661166139183) c1927trl c1927trr (by decide +kernel) c1927trl_closed c1927trr_closed
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2831859845150) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 11734348817
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc8f3d00c00f130f4032
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c003ffc800e0c380c3
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 11907148817
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80030c3fc32fcc8c3d00c00f13cf7cf2
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 11971148817
noncomputable def c1930tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb3ab18cab19d6ac632ac40029dcc9a1000ac632684002b98c9a10166c632ac4002800058d9d6a000227400031882810000000060000000032810000e620a06b5a800089d
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a80eeab12cea001eae4b3a80eeab1ad6a7732ac405980eeab19d6a03baac40599dccab12cea7732ac675ab98cab10166e632ac4b3ab98cab1ad6ae632ac675a9dccab1
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979282864817) c1930tll c1930tlr
noncomputable def c1930trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b98c64f0166c63195eb5a8007747000a001dcbe75a8007747000ac63193c0001dcc4030000c63185eb588000382ad6a001eae405580003820000c63100c00000ee617
noncomputable def c1930trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x275a80ee657ad6a03b995eb5a9dcc6572cea773195e75a9dcc6572cea03b995e75ab98c657ad6ae63195c059b98c6579d6ac63195eb5ab18c6572ceae63195c0599dcc657
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771669673559) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704353032889) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x771dcc7318c6300038000), (unpackWindows 6 3 5 0x2b5aceb52cea02cc0028000), c1930t⟩
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tll.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tlr.values = true := by
  decide +kernel
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979282864817) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trl.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trr.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771669673559) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704353032889) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 12035148817
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf000fcf2ffc80c30cc8032f0c8c3d00c00f13cf7f32
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 12230348817
noncomputable def c1932tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aba800058d0000000ca04002800058d0012e83b3001760007cc00012783b300004ee0ecc005d8edc32e017641d0cb805d87dc32e000480f0cb800000000602ab9000018005d803c32e01766f70cb8
noncomputable def c1932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f55800091e01560000e09755800038205eaedc179417ac1d05e505ea7dc179417aef705e505ea001d79400bee19ab1bd56000eb2400b9e19ab100007866e9400b80f9ab1002ee866ac417a80f05e5
noncomputable def c1932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69049253) c1932tll c1932tlr
noncomputable def c1932trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf07170000783920c00041d0483002fb83999800b9e0e666002ee83999800b80f0666bd56edef70af55c1dbdc2bd567def70af55ee0edc2bd56783b70af55ba0edc2bd5603ef70af55ef7bdc2
noncomputable def c1932trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe83a17c0006e0e85f002eedc1d5c00bc1d0757002e7dc1d5c00bef7075705ebbdee0bc17a9f7b82f05eaedee0bc17a80fb82faaea001e0bc17a9e0e82f05eb076e0bef5580f0757
noncomputable def c1932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119407) c1932trl c1932trr
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3252766670274) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1bdeddbd9f7b83b603ef7b83b703ee107400786e0e741c78380038000), (unpackWindows 6 3 5 0xb82f5aaeb7aac0028000), c1932t⟩
theorem c1932tll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tll.values = true := by
  decide +kernel
theorem c1932tlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlr.values = true := by
  decide +kernel
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69049253) c1932tll c1932tlr (by decide +kernel) c1932tll_closed c1932tlr_closed
theorem c1932trl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trl.values = true := by
  decide +kernel
theorem c1932trr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trr.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119407) c1932trl c1932trr (by decide +kernel) c1932trl_closed c1932trr_closed
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3252766670274) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 12291148817
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135ab98cab1ad6ae632ac535ab18cab1ad6ac632ac409ab98cab14d6a0002276b5a800089d000000006000000003281000a000163409ab18cab1
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x558000382ad620000e0ab5a8007ab90012c632b24004b98cac94d6a03baac6b5a80eeab14d6a7732ac6b5a9dccab1001203baac409a8007ab9
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41504524977) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135ab18c657ad6ac63195eb5a80077470012c63195c09ab18c6570000e63249c002800772f0000c64920c00000ee6170000c63249d35a8007747
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a03b995eb5a9dcc657026a03b995d35a80ee6570012773195c09a9dcc657026ae63195d35ab98c657ad6ae63195d35a9dcc657
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1268303447) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31245443) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x771dcc7318c6300038000), (unpackWindows 6 3 5 0x2b5aa6b5026a00240028000), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41504524977) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1268303447) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31245443) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 12550348817
noncomputable def c1934tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058d000ae625634ab95eeeab00000000ca0400031232812ae4e63aac0ab91eeeab00000000060000039891802ae403baac0ab932eeab0
noncomputable def c1934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55b1cc92601577732498ab8deee5d501560000e080559dcc9262ae2e639754ab89eee5d50156c756324055ddd58c92ae203b9754ab8b2ee5d5
noncomputable def c1934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22982514889) c1934tll c1934tlr
noncomputable def c1934trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31cc483000003b985d715b2f7bba5c577bdeee80001dcc4835c5603deee9715b997bba5c567732ee9715b1ccbba5c577732ee97159ef7bba
noncomputable def c1934trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1577bb991cab8def772f01567bb991c055b2ee6472ae2e65dcbcab89ef772f000a001dcbc002ddcc72f2ae203ddcbcab8b2f772f
noncomputable def c1934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60352023) c1934trl c1934trr
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319358906) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbdeecbdcf7bb99701ef7bb99771eee731c03baee631cc3b98e6240038000), (unpackWindows 4 3 5 0x2ae202ac0028000), c1934t⟩
theorem c1934tll_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tll.values = true := by
  decide +kernel
theorem c1934tlr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tlr.values = true := by
  decide +kernel
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22982514889) c1934tll c1934tlr (by decide +kernel) c1934tll_closed c1934tlr_closed
theorem c1934trl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trl.values = true := by
  decide +kernel
theorem c1934trr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trr.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60352023) c1934trl c1934trr (by decide +kernel) c1934trl_closed c1934trr_closed
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319358906) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 12569548817
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcceffcbc0efc3bfce
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 12572748817
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c803233f4ffdf0c83f130f43f000c00f003c4f3d
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc0f30c3ff0ef33bc0e0038c0e3c3bfce
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 12575948817
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0fff38033f03bf0ef33800f
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 12585548817
noncomputable def c1938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c1938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff4cfdf0f4f3dfcf7cfd
noncomputable def c1938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1938tll c1938tlr
noncomputable def c1938trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe00cff3ef3cbff2f0fbcfe
noncomputable def c1938trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c1938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1938trl c1938trr
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1938t⟩
theorem c1938tll_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tll.values = true := by
  decide +kernel
theorem c1938tlr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tlr.values = true := by
  decide +kernel
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1938tll c1938tlr (by decide +kernel) c1938tll_closed c1938tlr_closed
theorem c1938trl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938trl.values = true := by
  decide +kernel
theorem c1938trr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938trr.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1938trl c1938trr (by decide +kernel) c1938trl_closed c1938trr_closed
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 12588748817
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2f0fbf323ff7c32f3c8c3d3cf40f100c00f00fc4cfd
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03c033f3fbffe003c30f
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 12601548817
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 12604748817
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3233f4ffdfcc83f130f43f000c00f003c4f3d
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc3f30c3c3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 12607948817
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 12611148817
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80330c3fc32fcc8c3d00c00f13cf7cf2
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 12675148817
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf00cc3f2ffc83f303cbc32fcc8c3d00c00f13cf7cf2
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 14595148897
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc32c00c0ff03c4c3d00c0c0cf030c32
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 14083148937
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3df0cbc0c00c000c30300f1
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 14111948977
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32303803f03c4c3d00c0c30f0300fd
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 14095949137
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28019edc4ba20001b9005481bddb82d540037b10a97000dec4016e000327005a81bdda80000000060000067b318000000cf6652aa880006b4
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb55000d8f72a5c00663dc054833d74e016a06f55b80028007ba7000adeeea94002b7bbad50001d98ca04002800048d000b9ecd2340548000382
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x19e81bd00339ecc0068000), (unpackWindows 6 3 5 0x5a952e2d5402a40028000), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 14127949137
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28017dd44b5e0001770a96800bdbc015205ef2d0054ed7bcb42a5abdaf6f000002fb894016a0002e700005f711800000000060000066711800001bcce250002af799a4
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa96af797cf2a5a005dfbc05482fb6c601520000e08054ef336c6000a001ea9c002800048d000b99c52340004e232814b5fb5ed79000000032810001b88ca04002df7148d
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1294799975908) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbef6bd817b5ef2005f799df71cce2bdac0058000), (unpackWindows 4 3 5 0x2a5a02a40028000), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1294799975908) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 14111949177
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32333833f03c4c3d00c0cf0f0f03fd
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 16662348977
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc00ef038c3d00c0c0c03c7c32
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 16662349177
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffcce33fff0ef3cbc0e033bc3230f4f3d3cf00300cc0c3c03c7f32
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 17052748817
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200cbc32fcc8c3d00c033003c4f3d
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fff0e303bc0e3c3bcce
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 17692748817
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8cfd3ff40320fc4c3d00c03f003c4f3d
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffcceff380f3f038f0effc800e303bf0e
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 16694348977
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3f300f100c00f033303f1
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcfefff8cfff0f833efccbcf2ffcbf3e
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 16694349177
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbffef0f8ffdf0cbcfe30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 17084748817
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf32f3c83f230f4f3d00c033003c7c32
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff83c333fc3fefcf8cfef3f8ffe
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 17724748817
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfd3ff43f100c03f003c4c3d
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 18307148877
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbf3203cbc323cf7032ccc80f13c33f0cf0300300cc0c0c0c30c3d
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fff0fc3f33fc3c3330fcc3f00c3f2cfcbff2fc0cfc3
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 18307148937
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc32f00fc3ff0300f100c000c3030c3d
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 18307148997
noncomputable def c1961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff00fcc03f00cc3ff0c80f130f4c0c00c000cf030003
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1961t⟩
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  decide +kernel
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 18307149197
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fcc3df0cbc3c00c0c3c03c7c03
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 18947148937
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f4f3dff33ccc3f300f1fc3030c3c30c0c00c000cf030ccc
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3cfff2fccbcf2f0cfff3
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 18947148957
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320cf4f3dfcf40f100c0cccf330c3d
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3cbc33f0ffcff
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 18947149197
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3df0cbcfc00c0cfc03c7c33
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 20483148837
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3df0c83cc00c000c03300f1
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 20502348877
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff033bcf2ffc83cef0c8c3d3cf43cc00c033003c7f32
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 20495948897
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c3fcf0ce0cff4f032f00fc00f103fc403f0000c0f0f000f30303d
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 20527948897
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fffc0fc00ff3c3f833fd3c0cbc03f03fc403cc003c403f0000c0f0f03c330303d
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 20483148937
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccbcf2ffc8c3d3cf43cc00c033003c7c32
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 20547148977
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0c333ffcf20ccbf32ffc803230f4f3d0f30030003030c03c7c32
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 20867148977
noncomputable def c1972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80c3f0c8c3d3cf43cc00c033003c4332
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  decide +kernel
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 20995148977
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf2030cf3df0c80f100c03cc30f4332
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 21059148977
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff030ccff000fcf2ffc83030cc8f3df0c80f100c03cc30f7f32
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 21251148977
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf203ccf3df0c80f100c03cc30f4332
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 21379148977
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fc0f3f3cbff230fc3323cf7c3203c403003303cc30f7f32
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 21635148977
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffffcbcf20fc80f30cc8f3df0c80f100c03cc30f7f32
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 21699148977
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03cfcf2ffc83f30cc8f3df0c80f100c03cc30f7f32
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 20867148997
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20c0cf3df0c80f100c03cc30f7f32
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 20995148997
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff030ccffffcbf32f3c8303f0c8f3d00c80f100c03cc30f4332
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 21059148997
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc003f3cbff20c0cf3df0c80f100c03cc30f7f32
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 21571148997
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20cccf3df0c80f100c03cc30f7f32
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 21635148997
noncomputable def c1983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffffcbcf20fc8333fcc8f3df0c80f100c03cc30f40f2
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1983t⟩
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  decide +kernel
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 21699148997
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03cfff20ccc3f3fcc8f3df0c80f100c03cc30f7cf2
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 20495949077
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32333b03f03c4c3d00c0cf00ff03fd
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 20483149097
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c8cff03c40300ff0c3d
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 20495949137
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff400f103fc4303d03fc0fff0000c0f0f03cfc003fc
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff03fc30fff0ffcffce3c0c8f0ce3cf3bc03f
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 20527949137
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40ffc0fff0fffc00ff033fc000c00ff03c3f0f3fc
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffff03f0c3fff0ff3c3f8f3fe0cff43ffd3c0c8fffe
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 20495949157
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03f0c3fc33fd3c0c8f0ce003c40ff1000c0f0f000ff0303d
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 20527949157
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f0c3fc33fd3c0c8f0fe003c40ff1000c0f0fc00ff0303d
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 20547149177
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f20f0c0f100c00fc0ff0c3d
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 20867149177
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbcf20fc83c3f0c8c3d3cf43fc00c033003c7f32
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 20995149177
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccffffcbcf20fc80c30cc8f3df0c80f100c03fc30f7f32
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 21059149177
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000c3f2ffc8303fcc8f3df0c80f100c03fc30f7cf2
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 21379149177
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333fcc3d00c03fc03c7c32
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 21635149177
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fccc3d00c03fc03c7c32
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 21699149177
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fccc3d00c03fc03c7c32
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 20547149197
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc320f0c0f100c00fc0ff0c3d
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 20867149197
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf20f0cc3d3cf43fc00c033003c7c32
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 20995149197
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff030fcf2ffc83c30cc8f3df0c80f100c03fc30f7f32
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 21059149197
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0fff2000c3c3fcc8f3df0c80f100c03fc30f7cf2
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 21379149197
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fcc3d00c03fc03c7c32
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 21635149197
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fccc3d00c03fc03c7c32
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 21699149197
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83f303c40300ff0c3d
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 21766348977
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f7c3d03c4cf100c3030c033cf1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcce03fccfff0cbc0e3ff7ffd30c8cce
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 21766349177
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffdf0f43f130f4cfd33c73fc03c703c00c3030c3f3cf1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fffce33fc3fff33bc0e3338ff233cbcf2ffc8fce
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 22796748817
noncomputable def c2007tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c03c7f3f0003c40ff1ccfc3c3f00cfc303f0000c003f030fc0f3f0
noncomputable def c2007tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff40ffdccff7c3fd0cff4f3fdc0ff4303d00ff4fff10ffc73ff1fffc4c3fd
noncomputable def c2007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2007tll c2007tlr
noncomputable def c2007trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033bc0ce30038f032c003bc00e000c8fffdffff43ffd33ff7cffdcfff70032
noncomputable def c2007trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcc0f3003cf00f3f03cf33ce3cf3bf0cecc338f0ce0cf3bf3ce
noncomputable def c2007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2007trl c2007trr
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2007t⟩
theorem c2007tll_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tll.values = true := by
  decide +kernel
theorem c2007tlr_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tlr.values = true := by
  decide +kernel
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2007tll c2007tlr (by decide +kernel) c2007tll_closed c2007tlr_closed
theorem c2007trl_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007trl.values = true := by
  decide +kernel
theorem c2007trr_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007trr.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2007trl c2007trr (by decide +kernel) c2007trl_closed c2007trr_closed
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 21775948817
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc0fccff333bffdf0cbcce0ff4c3df0f4cf100c00f1f3c4ffd
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 22172748817
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83fd00c8c3d00c033003c4f3d
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fcccef3cbff20c38fce
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 22812748817
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c80320ff4ffdf0c8c3d3cf40f100c03f00fc4cfd
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffffcef338fce03ccf0efc3bc0e0038c0e0c38cce
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 21871948817
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd33c7cf100c303003c4c3d
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fccfefff7c32f0fbcfe
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 22511948817
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff4c3d00c3c3003c4cfd
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfef0cbc3e33fbc33
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 22204748817
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc83fdf0c8c3d00c033003c4f3d
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fc3fe0fcbff233f8ffe
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 22844748817
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f43fd3ff43f100c03f003c4c3d
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 23046348837
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc320f380f100c000c0330c3d
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 23046348877
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc00e0f38c3d00c00cc03c7c32
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 23046348937
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c83ce3cf40f130f40cc00c03300f33c32
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 23046348957
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c00ccc330f31
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33fc3ce30f7c3df0c8fce
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 23046349037
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f40f1c3c4cf130f00fc00c3030f0c30fc
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfceff38cfff0383ce33f7cfdf0cb3ce
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 23046349057
noncomputable def c2020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83ce03c403003f0c3d
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2020t⟩
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  decide +kernel
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 23046349077
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33ff3cef0c8c0e0f38fce
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 23046349137
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf103c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff38cff0f38ccef338fcef0c8ffdfff4cfd30f7c3d0ff7c0e
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 23046349157
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1c3f00f100c303003f0cf1
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfceff38cfff0cbc0ef0f4cfdf3f43ce
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 23049548817
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f130f7c3100c303130c40f1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33ff3cef0c8c0e0f38fce
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 23436748817
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc320ccbf3230f4f3d00c033003c4032
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0c30f0ccff0c380ce0fcbff200383ce
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 24076748817
noncomputable def c2026tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc400f1c03c40ff1f0fc0f3f0000c003f0c0fc3f3f0
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff43ffdcfff4fffd0cff733fd3ffc7fff10c0f7f3fd
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2026tll c2026tlr
noncomputable def c2026trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33b00cef0338f0cec003bc00ec00c8f0320003800ce
noncomputable def c2026trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ffc03cfc0f30c3fff3cec0f3bc3ce3cf3800f3
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2026t⟩
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tll.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlr.values = true := by
  decide +kernel
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trl.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trr.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 23439948817
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c3ffc83ce03ffcf2f0cbf3230f40300cc00f13cf43f2
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 24079948817
noncomputable def c2028tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f43f000c0cf0f3c00f1
noncomputable def c2028tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf23ff7ffdf0cbcf2
noncomputable def c2028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2028tll c2028tlr
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff03fc0cc3f33f38ccef3383ceff380ff
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2028t⟩
theorem c2028tll_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tll.values = true := by
  decide +kernel
theorem c2028tlr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tlr.values = true := by
  decide +kernel
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2028tll c2028tlr (by decide +kernel) c2028tll_closed c2028tlr_closed
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 23062348817
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20f38f3df0c80f100c033030f7f32
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 23449548817
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cbc32fccbcfd3cf7f3dfff7c3d3fc4c3d03c40300cc033133c433d
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fffce0f0fcff0f3bf0ef33bff20fc8ff2f038fce
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 24089548817
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7f3d0cf4f3d33f4c3d0fc4ff103c40300fc033133c7c3d
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccffff383f3f3fc3cef03bcce3fc8cf2f3c83f2ffc8fce
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 23452748817
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bcf2ffc80c30cc8f3df0c80f100c033030f7f32
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 24092748817
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf323ff4032f0c8c3d3cf40f100c03f00fc4cfd
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f3bfce03ccf0efc38c0effc800ef03bcce
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 23135948817
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf233f4ffdf0c83f130f43f000c00f003c4f3d
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc30330fcf3ff3383cef03bf0e033bfce
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 23455948817
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffc83ce0c0fc32fcc8c3d00c00f13cf7cf2
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 24095948817
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33330fcf3ff3383cef03bf0e033bfce
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 23078348837
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc320ffb3fe03c70f100c300c3330c3d
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 23078348877
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f70f130f40fd3333ccc00c0c30f0c00f1
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0f83fef0cb03e30fb3fe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 23078348937
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c83fe3cf40f130f4ccc00c030c3f33c32
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c2040M : Machine 4 := unpackMachine4 23078348977
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd03c4c3df3f7c0c3330cf000c3c30f3c3ccc
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef3f83fefff8f3efcfbc3ef0c8c3e0cf8cfe
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 23078349037
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0cbc3e3ff8cfd03c4c3d33f0030f0c3c3cf3f3cfd
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 23078349057
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefff8c3df0f7cfc00c0cfc03c7c32
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 23078349077
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc32f0f8ffe33f40f130f4cfc00c3c30f3f3cfd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 23078349137
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3e33f7cfd3ff7cfe
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 23078349157
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d33f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfefff7c32f0f83fe
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 23078349177
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83fe03c403033f0c3d
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 23081548817
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef0f83fefff8cfdf3f40f100c3c3130f7c32
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 23084748817
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33f8c3d00c00f1f0cbcfe
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 23087948817
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xff8cff30f403003c7c32
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 23094348837
noncomputable def c2050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc003300c0330ff000c03f0cfc3ff0
noncomputable def c2050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4fccf3303cccf33fcc
noncomputable def c2050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2050tll c2050tlr
noncomputable def c2050trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32cff4ffdfff7cfdffc4c3d33f43fd
noncomputable def c2050trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33ff3fe33fbcfe0ff8ffe
noncomputable def c2050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2050trl c2050trr
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tll_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tll.values = true := by
  decide +kernel
theorem c2050tlr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tlr.values = true := by
  decide +kernel
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2050tll c2050tlr (by decide +kernel) c2050tll_closed c2050tlr_closed
theorem c2050trl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050trl.values = true := by
  decide +kernel
theorem c2050trr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050trr.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2050trl c2050trr (by decide +kernel) c2050trl_closed c2050trr_closed
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 23094348877
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd03c43f130f4ccc0f303f000c0cf03fc0fcc
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8cff0ffb3fe3ffb0fe33fbc3ef0cb03e03fbcfe
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 23094348937
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d3330fcc00c03f00c300f1
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fefff8cfff0fbf3efccbcf2ffcbcfe
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 23094348977
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d3330fcc00c00f00fc00f1
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffcfe0ffbffef0f833efccbcf2ffcbf3e
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 23094349037
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3e33f7cfd3ff7cfe
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 23094349057
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3ef3f4ffdfff7cfe
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 23094349077
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbffef0f8ffdf0cbcfe30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 23094349097
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c83f130f4cfd0ff0ffc00c03f033f00f1
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbffe33fbcfe0ffbc3f
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 23094349137
noncomputable def c2058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc3fefffbc3e3ff7c32f3f8c3d03c43f10ff00300fc0cfc3ff0cfd
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  decide +kernel
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 23094349157
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f130f43fc00c03f033f0ffc
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff8ffefff8cfe3ff7c32f0fbcfe
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 23094349177
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbffef0f8ffdf0cbcfe30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 23097548817
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8cfff0fbcfe0ff8cfd3ff43f100c00f130f7c32
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 23484748817
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff83f2ffc83c3fcc8f3df0c80f100c033030f7cf2
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 24124748817
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfd3ff43f100c03f003c4c3d
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 23487948817
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fef3cbff20f0cf3df0c80f100c033030f7f32
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 24127948817
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ffbc3ef3fbffe3ff4c3d33f40f100c03f00fc7c32
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 24387148837
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc320f0ccff0f300f100c000c0330c3d
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 24387148897
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3ff00fc0c30f0c0fff0c80f130f40cc00c000c0f30003
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 24387148937
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ffffcbf32f3c83c33cf40f130f40cc00c03300f33c32
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 24387149097
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fcc3df0c83fc00c00fc03c43c3
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 24534348817
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f3bff203383c3fcc8f3df0c80f100c033030f7cf2
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 24707148817
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c3f3cbff233fcf3df0c80f100c033030f7f32
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 24835148817
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fff2030ccfffccbc320cc8c3d00c00f13cf7cf2
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 25027148837
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f10f333cc3f330cc333300c00c000c0333ccc
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f330f7c32cfcccff
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 25027148937
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ffffcbf32f3c83f33cf40f130f4ccc00c030c3f33c32
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 25027149097
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3df0c8ffc00c0cfc03c43f3
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 25356748817
noncomputable def c2076tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001634002cde958d5f3c03eefe000000032810000f48ca0799580fbbf02c5803eefc005580fbbf0000000006000004de91808e5603eefc331600fbbf0
noncomputable def c2076tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabe1f77cf9caf87ddf3e4b1c80fb5ddcc7203ed7757cc80fb5dd01627ddf2c63989f77cb12c727dde2b731c9f778ad5f327dde2b79989f77cb1
noncomputable def c2076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 704084141) c2076tll c2076tlr
noncomputable def c2076trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5880fb65e8e6203ed9780559e6fe262af803cfcf97cf0007f4ecaf8000287a2ce0000a1e5f280000e099ca0000382f7a80000e0b9ef0000a1e
noncomputable def c2076trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ce0007dd3e7bc001f74c00280079af2af8001f74f2be0007dd3cc58001f9b80001e6f4838e56001f9bb9958007e6e2c58001f9b800000f3797
noncomputable def c2076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3957947610718) c2076trl c2076trr
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f33cdf37a40038000), (unpackWindows 18 3 5 0x39ef2f9e8b3995f0abe2f99cc7258e7998c731016398b0b16732b8e5602ac0028000), c2076t⟩
theorem c2076tll_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tll.values = true := by
  decide +kernel
theorem c2076tlr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tlr.values = true := by
  decide +kernel
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 704084141) c2076tll c2076tlr (by decide +kernel) c2076tll_closed c2076tlr_closed
theorem c2076trl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076trl.values = true := by
  decide +kernel
theorem c2076trr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076trr.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3957947610718) c2076trl c2076trr (by decide +kernel) c2076trl_closed c2076trr_closed
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 25369548817
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf4cfd3ff43f100c03f003c4c3d
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffffceffcbc0ef3383f3
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 25372748817
noncomputable def c2078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf23ff4032f0c8c3d3cf40f100c03f00fc4cfd
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff03cc3f333fff0ef33bc0e0038c0e3c3bfce
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tl.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 25375948817
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c03f003c4f3d
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcf3f03fccffff383f3f03bf0ef338c3f
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 25385548817
noncomputable def c2080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3d33f7cfd03c43f100c03f0f0c4c3d
noncomputable def c2080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f3f0cbc3ef3f8cff
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2080t⟩
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tl.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tr.values = true := by
  decide +kernel
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 25388748817
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfd3ff43f100c03f003c4c3d
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbffe0fcfcff
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 25391948817
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff80ff33c0c8f0fe3cff8303d0cff400f1000c00ff003fc43ffd
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 25401548817
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3fffffbc3ef3f83f33ff4c3d33f40f100c03f00fc7c32
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 25404748817
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f4ffdf0c83f100c03f003c4c3d
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333fcffe33fbcfe0ffbffe
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 25407948817
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f83f33ff4c3d33f40f100c03f00fc7c32
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 25475148817
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333ffc3200c00f130f43f2
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163
