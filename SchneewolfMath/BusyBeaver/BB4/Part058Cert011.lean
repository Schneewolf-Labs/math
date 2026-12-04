import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c1388M : Machine 4 := unpackMachine4 7886701207
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16004572c40580055cb1866001572c73060002a9d00002959e54b060002a9d000a000aab40004acf28100000008a040000aaf281833600010200000000100830e00004000558000100000a014ad000000055795
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58005265b8660000188c0580002957cc32002215b30c80028562c32002215a198000060b2c18000b728002805583e000a295a0fb30600003822c180022bb73060008aed000a0001628b0c8002856
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308546059441) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x52b005500a400200010000), (unpackWindows 8 3 5 0xcc32586619800b0cc1858300028000), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308546059441) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 7950701207
noncomputable def c1389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7c3103c7031ff0003130c7f00cc00f00f000000c000c000c03cc0
noncomputable def c1389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdfcf7c3d3cf40fdc0f7ff100f73f1f3c43f13fc4c3d
noncomputable def c1389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1389tll c1389tlr
noncomputable def c1389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcef338fcefc3bc0e3c38ccefccbc323ccbffdcff4ffd30c8c0e
noncomputable def c1389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f00f0c3c0cfcf0f0c30f0f303c00c303030c00f
noncomputable def c1389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1389trl c1389trr
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1389t⟩
theorem c1389tll_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tll.values = true := by
  decide +kernel
theorem c1389tlr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tlr.values = true := by
  decide +kernel
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1389tll c1389tlr (by decide +kernel) c1389tll_closed c1389tlr_closed
theorem c1389trl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389trl.values = true := by
  decide +kernel
theorem c1389trr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389trr.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1389trl c1389trr (by decide +kernel) c1389trl_closed c1389trr_closed
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8078701207
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f00f30380fd30c8cce00f40f10fc7c000000c0000c4c3d
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 8142701207
noncomputable def c1391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f300fc303fc000cc00f300fc0003c000000030003c000fc00
noncomputable def c1391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3d0f0f4003d0c0f4f03d003c403f1000c430310f0c40ff1
noncomputable def c1391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261312) c1391tll c1391tlr
noncomputable def c1391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3320c038f0320f0c8fc320f3f403fd3ccf400fd0c3f43032
noncomputable def c1391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf3333cc00f3303cc30f3000ccc030c3383cce0cf38c303
noncomputable def c1391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1391trl c1391trr
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1391t⟩
theorem c1391tll_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tll.values = true := by
  decide +kernel
theorem c1391tlr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tlr.values = true := by
  decide +kernel
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261312) c1391tll c1391tlr (by decide +kernel) c1391tll_closed c1391tlr_closed
theorem c1391trl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391trl.values = true := by
  decide +kernel
theorem c1391trr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391trr.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1391trl c1391trr (by decide +kernel) c1391trl_closed c1391trr_closed
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 8206701207
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f00f30380fd30c8cce00f40f10fc7c000000c0000c4c3d
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 8270701207
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003ccce30c8c0ec00cc3d0fc403d00c40003003c0003c40fd
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 8398701207
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1000f430f13c3c7f0f13c0000031000003000cc00000f1
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0333003ff00e0c338c0330c0c8300ef00f4303d003f4f00e
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 8462701207
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7496b2810000000a2b28162767c4711c386276700051c386276714711c380000000002281000b500a2e930000b58e22e93062767000001000000000000100000a700000100000050004e930000058ba4e930
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xac8e22bba50000514577ab12b13b00a3889d2b13b8e23889d000ac00a2bba500000749d2595000050000289d00000000515950000093a4b281000008ba4b59500000009d25952b13b0000289d
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 329560705) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x50005162e00005009d262e2b13b0000038a01589c47115ed000050000038a000058ba4b62e00005c45d25d501589000515ed01589c45d2db90158900002db901589145d2db900005145d25d501589147115ed
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xac0004e4cb000ac8ba4e4cb000ac145d272f000acc45d272f000ac00002747016ac0005172f016ac1471172f000b500a2b65e2b13b00a2e3ca2b13b8e22e3ca000b58e22b65e016acc471172f
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23431292462) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24768903857) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 4 5 0x8e23800a38749d2c45d2145d2009d2c471114711000518ba4e8e22e00a2e0004e8ba4b8e22b00a2b0000200000), (unpackWindows 6 4 5 0x2b13b000b5000ac015890000500000), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 3) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 3) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 3) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 329560705) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 3) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 3) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 3) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23431292462) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 3) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24768903857) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 8526701207
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cbdc0d035072f60140d41cbd80d0350016f03428e00028050a38016e03428e0002c290a3872f70340c61cbd805031872f60340c61cbd800030800000000400054800010072f60000c61cbdc290318
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa6851b74ae580069ed015d034f2b400280029a5015c034f2b40029a79bb900002851a54000428d6950000014da540000a6d28100000008a0400051ad28100010a34a040005214695
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975083664208) c1396tll c1396tlr
noncomputable def c1396trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xae59a14dc22b97481b708ae58a14dc22b96281b708ae58002dc22b96001b708ae59a06dc2000a6851cd80028053736000a2851cd8002800048a2b96681a7b4ae5d2069ed000b0a35cd8002d214736
noncomputable def c1396trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15d034174c05742905d3015c014174cb771a0684f2ddd481a13c05700d05d32ddc001a13c0575214837015c000a13c0570a14837016e034dd9805bc0d3766015c68520dcb770a0684f
noncomputable def c1396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748886773186) c1396trl c1396trr
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748811217389) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x52143428285206980d300a70a4206800d000a10a369031a06140c00180010000), (unpackWindows 5 3 5 0xb7015c572c0028000), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975083664208) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396trl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396trl.values = true := by
  decide +kernel
theorem c1396trr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396trr.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748886773186) c1396trl c1396trr (by decide +kernel) c1396trl_closed c1396trr_closed
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748811217389) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 8590701207
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001228000005369500002851a5400280029a500000008a040000a6d281000000004000548000100000a01428e0000428d281
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5700505d372ee000162cae58002bc3015c000a13eeb38000383000a2851cd8e73800038359ce0000e0d7758000383
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671430454) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xa1400a601400010000), (unpackWindows 9 3 5 0x3977015cbbacae5dd6759ce739c0028000), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671430454) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 8718701207
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d00f4c3d03c7fc000c43f1f303f003303c000000c003c00fc0
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfcfcf333c3cf00f3f38f0e3338f3203f4c32303b033
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 8782701207
noncomputable def c1399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7fc000c40f13c03f000000c00f003cc0
noncomputable def c1399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3dfcf40fd00f4c3d0fc4ff1ffc7c3d
noncomputable def c1399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1399tll c1399tlr
noncomputable def c1399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc0e3c3bf0e30c8f320ff4ffdfff4c0e
noncomputable def c1399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33f3bfcec0cf3f3
noncomputable def c1399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1399trl c1399trr
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399tll_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tll.values = true := by
  decide +kernel
theorem c1399tlr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tlr.values = true := by
  decide +kernel
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1399tll c1399tlr (by decide +kernel) c1399tll_closed c1399tlr_closed
theorem c1399trl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399trl.values = true := by
  decide +kernel
theorem c1399trr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399trr.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1399trl c1399trr (by decide +kernel) c1399trl_closed c1399trr_closed
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 8910701207
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8f3d03f403d03c43f130f7fc0fc03cc00c000003003c003c00031
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03f3f33fcf30fc3cf033cccccce3038f0e3f38cf3
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 8974701227
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc333ccc003300c0003000f003c0c
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7f310fc73f130c7c31ff30031c0c4f31
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc3f4cfd30f7c3d03f7cfd
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3ffcec03f0cf333bccef0cbcf2ffc8fce
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 8974701247
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5b89500008dc625400047718950001b8c4a05fdfee3196c00000008a040000b712817f7e00225b1fdf80004082f7e00225b00568000100000000004024b380001002f7e0001020bdfee3196c
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3bf78058ed97f7fb8d5f240028058ed97f7e2dc5f27bf94771ac52f7e2dc5f24bdfee357c97f7f1dc62f5fdfa3718bd2f7f1dc62f40028002db5efe40001687bf9005b8ad2f7e8dc62f7bf92371ac5
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4339393375645) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c771b46000a0001a28002a371b46fbfbb8c77f7efe8008dfd017bb8c77f7f258000382efdf18ee3d7bf7811b8f5000b18ee3d7bf7c778ed9efde8de3b64002c778ed9000a046e3d405e8008dfd
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3efb0002c6ffbed18ef11c05b0002c6ffbec046f11fefec63bfe2016c046f11c05b463bc47fbfa046ff8befe8002fe2017a046ff8bbf7c771b56efde016ed1bbf7a371b56017a000bf8805ec63bfe2
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671464262) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 708284121) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x463b0236016e3b8a371dc6200200010000), (unpackWindows 9 3 5 0x3fbf2f7ff7f405ef7f2efdff92c0028000), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4339393375645) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671464262) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 708284121) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 8974701327
noncomputable def c1403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf303fc00003c00fc0000c
noncomputable def c1403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfcc43f130f7c31ff3003130c4f31
noncomputable def c1403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1403tll c1403tlr
noncomputable def c1403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff7ffd30cbcfdfcf40fd33f43fd
noncomputable def c1403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cccefccbcf2ffc8fce
noncomputable def c1403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1403trl c1403trr
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403tll_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tll.values = true := by
  decide +kernel
theorem c1403tlr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tlr.values = true := by
  decide +kernel
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1403tll c1403tlr (by decide +kernel) c1403tll_closed c1403tlr_closed
theorem c1403trl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trl.values = true := by
  decide +kernel
theorem c1403trr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trr.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1403trl c1403trr (by decide +kernel) c1403trl_closed c1403trr_closed
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 8974701347
noncomputable def c1404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cc00003c00fc03fc0
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f7f3130c7c313cc43f1
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1404tll c1404tlr
noncomputable def c1404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32fff4c32f0c83fd03f4cfdf3f4ffd
noncomputable def c1404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cfcef3cbff2333b00f
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tll.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tlr.values = true := by
  decide +kernel
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404trl.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404trr.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 8974701387
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d3c0f4333100fc40ff1fc030003100000f000fc0003031
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c33ce3003cf00f3c0c8f0f20c3f403fd0c0c830ce
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 8974701427
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd0fc4f31fcc4c3d30c7ffc00c7c3c0003c00f3f3c31
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3cfceffc8ccec03cc32f0c8ffdf3f43fdfff7cf2
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 8974701447
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd0fc4f31fcc4c3d30c7ffc00c7c3c0003c00f3f3c31
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3cfceffc8ccec03cc32f0c8ffdf3f43fdfff7cf2
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 8974701467
noncomputable def c1408tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbab5a540000aad28100006ab5a5400000022812df22aadf51f7c8aab7d4000156b4a04b7cd5ab7d42df20019f51f7c80067d42df20000c200000000100015200004032f480001007df20000c21f7cd5ab7d4
noncomputable def c1408tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbe5e0355b76f97aeb2bc1000a0355b76f979ab2bc1be5e014af040029ab2bc1000abacaf05f7c80555bd7df2bab56f4b7c80555bd7df26ab56f40028002aa5be5e000aa94b7c9aad5bd2df2bab56f40028052bc1
noncomputable def c1408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 349845) c1408tll c1408tlr
noncomputable def c1408trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xabab60daf97805582e000a6ab60daf979aad82e000a000122af97800049abe5ebab60b805b8aabae5016f56aeb972fbd5abae5016e001ab96f97b5756dd000b55d5b76f97d5756ddcbee001ab972fb8aabae5
noncomputable def c1408trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcbe0000a55f2f855759370160000a55f2f83575937cbe003564dc0583575937016155d64df2fbd575ccacbeed5d732805bd575ccacbee035732805b8002ccacbee000b32805b80d5cca016ed5d732805800d5937
noncomputable def c1408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671438902) c1408trl c1408trr
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727144157) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x155d5aba80d500aabab4d568aabab5600180010000), (unpackWindows 7 3 5 0xfbe4b7ce5f7016f7cbc0028000), c1408t⟩
theorem c1408tll_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tll.values = true := by
  decide +kernel
theorem c1408tlr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tlr.values = true := by
  decide +kernel
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 349845) c1408tll c1408tlr (by decide +kernel) c1408tll_closed c1408tlr_closed
theorem c1408trl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408trl.values = true := by
  decide +kernel
theorem c1408trr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408trr.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671438902) c1408trl c1408trr (by decide +kernel) c1408trl_closed c1408trr_closed
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727144157) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 8974701527
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7f310fc433100c4c31f0c4f31
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffd30c83fd03f4cfdf3f4ffd
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cccef3c8ff2ffc8fce
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 8974701547
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd0fc4f31fcc4c3d30c7ffc00c7c3c0003c00f3f3c31
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3cfceffc8ccec03cc32f0c8ffdf3f43fdfff7cf2
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 8974701567
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdf0f40fd0fc4f31fcc4c3d30c7ffc00c7c3c0003c00f3f3c31
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfff3bcce3f3b00fffcbc32f3cbffd0ff4ffd30c8cce
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 8974701587
noncomputable def c1412tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031fc0f3f33c000c7f0c000000f000fc003fcc0
noncomputable def c1412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f4333d3ccf4303d0ccc403f103fc4f03d
noncomputable def c1412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c1412tll c1412tlr
noncomputable def c1412trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c8f3323c3c83032033f43cfd00ff4f032
noncomputable def c1412trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0cf3333cc30f0f33833ce3003cc0cf
noncomputable def c1412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1412trl c1412trr
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1412t⟩
theorem c1412tll_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tll.values = true := by
  decide +kernel
theorem c1412tlr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tlr.values = true := by
  decide +kernel
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c1412tll c1412tlr (by decide +kernel) c1412tll_closed c1412tlr_closed
theorem c1412trl_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412trl.values = true := by
  decide +kernel
theorem c1412trr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412trr.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1412trl c1412trr (by decide +kernel) c1412trl_closed c1412trr_closed
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 10254701207
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f4c3233383f10003c0000c4c3d
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 11662701207
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f40fd30f7c3dc3f4ff10fc73f1c0c4000f000031c3c7ff1
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33cf03300fc03fc0ffcef338fce3038ffdfff4c32333b003
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 11726701207
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f13c3c7c0f1c03c4c0f10c3c40031c00c730000000030003c00000f1
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f7c03dfcfc4003dc00f433f1ccfc4c3f100fc703f1f0fc4f3f1
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc038f00ef00c830320c03bc0fdc00cb00fdcc0f400fd303f4c032
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00fcc00cf003fc00cc003f000cf0ce0c33b30cefc3383003
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 11982701207
noncomputable def c1416tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c7f300fc303fcc03f003fc0000000f000fc000f300
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33d003f40c3d0f0f4fc3d000f4303d003c403f103fc4f03d
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c1416tll c1416tlr
noncomputable def c1416trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0f338f3320c0383c0e3c0c83c320f3f403fd0c0c8fc32
noncomputable def c1416trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf3333cc00f3303cc30f0f00cc3033000c30033300c3303
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1416t⟩
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tll.values = true := by
  decide +kernel
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlr.values = true := by
  decide +kernel
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trl.values = true := by
  decide +kernel
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trr.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 12238701207
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc323338c330fc4c3d0003c0000c40fd
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 12302701207
noncomputable def c1418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f1f0c7cf10fc70310003c0000c4c31
noncomputable def c1418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdffc4c3df0f70fd
noncomputable def c1418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1418tll c1418tlr
noncomputable def c1418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f38ccef33bc323ff7ffd30cbc0e
noncomputable def c1418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cf33c0ccc33f0cff33
noncomputable def c1418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1418trl c1418trr
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1418t⟩
theorem c1418tll_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tll.values = true := by
  decide +kernel
theorem c1418tlr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tlr.values = true := by
  decide +kernel
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1418tll c1418tlr (by decide +kernel) c1418tll_closed c1418tlr_closed
theorem c1418trl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418trl.values = true := by
  decide +kernel
theorem c1418trr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418trr.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1418trl c1418trr (by decide +kernel) c1418trl_closed c1418trr_closed
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 14158701207
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc733f13cfc403f13c3c7f0f10cfc430f1300c7c0313c0000000c00033000000c730f1
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00ffc003300fcf0cefc03830cefc33b3032f03f43032003f7c03d0c0f7303d303f4f00e
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 14222701207
noncomputable def c1420tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c430f1cc3c400310000330003c0030031
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc733f13cfc7c3f100fc703f130fc433f1
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1420tll c1420tlr
noncomputable def c1420trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8c0fdf03f400fdf00f4303dcc0f700fd
noncomputable def c1420trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ffc003300fcf0cefc03830cecc33bf0ce
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1420t⟩
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tll.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlr.values = true := by
  decide +kernel
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trl.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trr.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 14286701207
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f10c3c400f1c03c4c0f13c0000031000003000cc0030031
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f1000f433f1ccfc4f3f1c0fc4c3f13c3c7f0f100fc7c3f1
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320c038c0fdf03f70032cc0f400fd300f7c03d0c0f700fd
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fcc003f000cc03fcc338f0ce3c03bf00e0c33bf0ce
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 14350701207
noncomputable def c1422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c400310000330003c0030031
noncomputable def c1422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4f3f1fcfc433f1c0fc4c3f1f0fc733f1
noncomputable def c1422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1422tll c1422tlr
noncomputable def c1422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00ef03f430323c03b00fd0c0f7303d003f4c0fd
noncomputable def c1422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ffc003300fc0003cc338f0cefc33b0003
noncomputable def c1422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1422trl c1422trr
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1422t⟩
theorem c1422tll_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tll.values = true := by
  decide +kernel
theorem c1422tlr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tlr.values = true := by
  decide +kernel
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1422tll c1422tlr (by decide +kernel) c1422tll_closed c1422tlr_closed
theorem c1422trl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422trl.values = true := by
  decide +kernel
theorem c1422trr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422trr.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1422trl c1422trr (by decide +kernel) c1422trl_closed c1422trr_closed
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 14478701207
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000cc03f3c03800fd0c0c830ce300f430f100fc4f000000033000000c4303d
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 14670701207
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf003300fc30ce0c0c8f00ef000c303d00fc4c03d000c40000cc000f0000c3c400fd
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 14798701207
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d3c3c7f0f100fc400310000330003c00030f1
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc30cef00ccf00e0c0f400fd0c0cbf00e
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 14926701207
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03dfcfc4c03dccfc403f10cfc4f3f13c3c430f1cc3c4f000000033000000c7f0f1
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ffc03ffc33830ce3c33bc0333c0383032cc0c8c0fdcc0f400fdf03f7f00e
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 14990701207
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f4c03df00f4f3f10cfc733f1fcfc7f0f1cc3c4f0f1000c40000cc000f0000c3c403f1
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03ffc0ccc03fcc0cff0cef00ccf0330c338f00efc03bc0fd003f4c0fd0c0c8f0ce
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 15118701207
noncomputable def c1428tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc0cf30333c03cf0330c00000330003c000f0c0
noncomputable def c1428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf4303d30cf403f1000c430f10f3c4c03d
noncomputable def c1428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65472) c1428tll c1428tlr
noncomputable def c1428trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338f30e3fc3830320fcf400fd033f4f00e
noncomputable def c1428trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfcc03f30cffc3f3f00cfc0f3f33cfcff3
noncomputable def c1428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1428trl c1428trr
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c1428t⟩
theorem c1428tll_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tll.values = true := by
  decide +kernel
theorem c1428tlr_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tlr.values = true := by
  decide +kernel
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65472) c1428tll c1428tlr (by decide +kernel) c1428tll_closed c1428tlr_closed
theorem c1428trl_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428trl.values = true := by
  decide +kernel
theorem c1428trr_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428trr.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1428trl c1428trr (by decide +kernel) c1428trl_closed c1428trr_closed
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15182701207
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4f0f1fc3c400310000330003c00030f1
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc30cef00ccf00e0c0f400fd0c0cbf00e
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 15374701207
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf0f7ff130f40fdcfc4c310fc40310003c00c0c4ff1
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffffcef338fcec0fcc32f0c8ffd0ff73fdfff4cce
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 16654701207
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f4f3f1fcfc4303d00fc433f100000f000000c733f1
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f3c33bf0ce300ff3032303f7c0fd0c0c830ce
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 17998701207
noncomputable def c1432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f130c7c310fc40310003000f003031
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdffc4c3df0f70fd
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1432tll c1432tlr
noncomputable def c1432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033f3bfce300cccefff4c32f0cbcce
noncomputable def c1432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff30ffc3fc3ffcff
noncomputable def c1432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1432trl c1432trr
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1432t⟩
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tll.values = true := by
  decide +kernel
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tlr.values = true := by
  decide +kernel
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432trl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432trl.values = true := by
  decide +kernel
theorem c1432trr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432trr.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1432trl c1432trr (by decide +kernel) c1432trl_closed c1432trr_closed
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 18062701207
noncomputable def c1433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c1433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1433tll c1433tlr
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffccfff0ff0fff3ff03f300fc033f38c32333bcceff38c3f
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1433t⟩
theorem c1433tll_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tll.values = true := by
  decide +kernel
theorem c1433tlr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tlr.values = true := by
  decide +kernel
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1433tll c1433tlr (by decide +kernel) c1433tll_closed c1433tlr_closed
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 18126701207
noncomputable def c1434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1434tll c1434tlr
noncomputable def c1434trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec00cccef338fce30c8c0efff4032c0cbc0e
noncomputable def c1434trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcffcffcffff0ff0fff00f03f30fccff
noncomputable def c1434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1434trl c1434trr
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1434t⟩
theorem c1434tll_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tll.values = true := by
  decide +kernel
theorem c1434tlr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tlr.values = true := by
  decide +kernel
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1434tll c1434tlr (by decide +kernel) c1434tll_closed c1434tlr_closed
theorem c1434trl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434trl.values = true := by
  decide +kernel
theorem c1434trr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434trr.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1434trl c1434trr (by decide +kernel) c1434trl_closed c1434trr_closed
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 18382701207
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c0c4c310003c0000c7c31
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdc0f4c3d3fc7ff100f7c3d
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec00cccef338fcef0c8c0e3ff7ffd30cbc0e
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcffcffcffff0ff0fff00f03f30fccff
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 18638701207
noncomputable def c1436tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c1436tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1436tll c1436tlr
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffccfff0ff0fff3ff03f30cfc333f38c32333bcceff38c3f
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tll_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tll.values = true := by
  decide +kernel
theorem c1436tlr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tlr.values = true := by
  decide +kernel
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1436tll c1436tlr (by decide +kernel) c1436tll_closed c1436tlr_closed
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 18702701207
noncomputable def c1437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc70310003c0000c7c31
noncomputable def c1437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1437tll c1437tlr
noncomputable def c1437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffce30cfcce30cbc323338fce
noncomputable def c1437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff30ffc3fc3ffcff
noncomputable def c1437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1437trl c1437trr
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tll_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tll.values = true := by
  decide +kernel
theorem c1437tlr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tlr.values = true := by
  decide +kernel
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1437tll c1437tlr (by decide +kernel) c1437tll_closed c1437tlr_closed
theorem c1437trl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trl.values = true := by
  decide +kernel
theorem c1437trr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trr.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1437trl c1437trr (by decide +kernel) c1437trl_closed c1437trr_closed
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 18766701207
noncomputable def c1438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1438tll c1438tlr
noncomputable def c1438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffce30cfcce30cbc323338fce
noncomputable def c1438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff30ffc3fc3ffcff
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1438t⟩
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tll.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tlr.values = true := by
  decide +kernel
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438trl.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438trr.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 19086701207
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcfc4ff1ffc70310003c0000c43f1
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff38c33f0cfcce033b0ce3338fce
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff30ffc3fc3ffcff
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
