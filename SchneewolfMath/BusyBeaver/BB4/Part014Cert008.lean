import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c949M : Machine 4 := unpackMachine4 1067865547
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070010f073c133f3cfc00000fcc3f0001
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0fec3f8c3300cbc32cf34fcdff34c3e
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 1067897547
noncomputable def c950tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xae7794695c93d84531b24f611400094cc118699eb9dd000000840100062450c61a64ae7748693eb9dd007a4ae7740040094cb00000002005d10093c71b44024f1c0143eb9dd007a7ae774
noncomputable def c950tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x40002c297440007026d10001c09e86b9e2a57a18a48a969862922a5a61ae78a95e858922a501e9e292161a678a48501e9229214030f6246d0008a479e4002b9de7986992292169858922a5
noncomputable def c950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144501515357) c950tll c950tlr
noncomputable def c950trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x7a124fa6b807a7ae19e8699eb867807a4ae19e01e3eb867a1a4fae19e86992b867807a789d9201e922764a1a6489d920143d87648c6c0011268690095cf8030025b4e8693d8764a1a6789d92
noncomputable def c950trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xa5dae7ae2e976292b8b79dae7ae2e975892b8ba5d24fad8de75892b8b79d8a4ae2c42c000903a61ae7a6b911c000903a618a4a6b9e858929aea61624a6b9e862929ae7a1ae7a6b947493eb63
noncomputable def c950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178317945262) c950trl c950trr
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 177637167398) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x9eb92b3ebae78a46249e29223d824f009000), (unpackWindows 12 2 6 0x869a617a101e31ba570146d15d100c004000), c950t⟩
theorem c950tll_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tll.values = true := by
  decide +kernel
theorem c950tlr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tlr.values = true := by
  decide +kernel
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144501515357) c950tll c950tlr (by decide +kernel) c950tll_closed c950tlr_closed
theorem c950trl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950trl.values = true := by
  decide +kernel
theorem c950trr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950trr.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178317945262) c950trl c950trr (by decide +kernel) c950trl_closed c950trr_closed
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 177637167398) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 1067929547
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303f8c33f0cbffd00c8c3e0ff40010f04cfc00000fcf3f0ffd
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 1067937547
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc1f0f73c1f0043c13f07cfc00070fc00000fc33f3001
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc0fef0c8c3ec3fbffd00cb3fdf3f43fd3ff7032
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 1067945547
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0f043fd3ff7cfc00000fc33f0001
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfe30cc0fef0c8c3ef0f8cfe
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 1067969547
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8b637adead22d8a677ab4001d7adead1cd8deb7ab4000800266b00072677ab400000000401cdc800999c8b720026671cd8a677ab4
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x73720000e09b16d6f5bc5039a04cef95b168133be5039b3bd6f15b16cef5bc5000004cdc440004ef573900015bd5ce40e6d6f5bc5
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d7addb5800726776d6736299ddb5a2d8a6776d6001c0025b39cd880096ce000800016280e68000ca66c5a000329a2d880096ce
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x458000483039b5bd6379b16d6f58de6e4e000120c0e6cef58de8b637addb580e681338de6c5a04ce379b16cef58de
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982360942294) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2395652227970) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17add33bd6f59dea04cc0048000), (unpackWindows 9 3 5 0x45b9737316c5cd8800e6c5a07340020000), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982360942294) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2395652227970) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 1067977547
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83fd3ff7ffdf3f000100000fc33f03c1
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c3333fbcfe30fbc3e03f83fe
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 1067985547
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0320c0f800323cff7f3fd3c0c8000100f04f0fc0000000fcfc3f033fd
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cff0330fff8fffeffff8f3fefcffbf0fe003f8f0fe0cff80ffe
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 2351041547
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf0323f0403203f83c1c004c01c3f0000c0000fc00073c1
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 3631041547
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0fe3f04032c3fb0010f070fc00000fc00073c1
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 4911041547
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03f8032c0cb0fecf070010f070fc00000fc0004fc1
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 16431041547
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cf032ff0403203fb3c1f0043c1000400003f30fcc004fc1
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 2363841547
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1f307c0133043c1c0070fc000703c000300003f0c01
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30cc0fec3fbc0fffcb3f23fcbcf2c0c8cf20fcb03e
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 4923841547
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8cf23f07fc100cb0010f070fc00000fc00073c1
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f0fe30cfc0fffcb03e0fcb3f23fc80fe
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 17723841547
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3333fcffef3f83fefff80fe0fcbc3e0f0400003f000100c8cfe
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 2367041547
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff003fc30ff000fc000000fc0300f0c0fc
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc80fc10ff0403c1000040f010c30433c1
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff8c3fe03ff8c0fe03fc8c03e003f803fe
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3c0ff30c3cc03f30cfcc3ff3
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 4927041547
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f800fe00fc80fc1000c80ff203c040ffc0000400fc000000fc000ff003c1
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c3ff30cfcc0ff30c33c30330c3cc0ffe00ff8c3fe33ff803f3
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 17727041547
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff200f04003200fc80001000000fc0003f00f01
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00fcc30ff0cffcfffe003f8f0fe3cff83033
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 2306241567
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0013007c0103f30fc0003000c0f0001
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccfcfc8ff233cbcf20fcbff2
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 3586249567
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300cb001c0370fc00000fc00043f2
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 3586257567
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300cb001c0370fc00000fc00043f2
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 3586265567
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300cb001c0370fc00000fc00043f2
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 3586273567
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0700d0c073013c070fc00070c000000c003f3001
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c03330ccc0fcfc8ff203cb0f20fcbff2
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 3586289567
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c0320fc8c33000400d0000c0003f300d
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 3586297567
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034c01f00400100000fcc3f3001
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333cff2c0c83f2cfcbff2
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 3586313567
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f230cf00d00000fc0004032
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 3586329567
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffcb03dc00403dc3f000030000fc0004032
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 3586337567
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffc8032300703d000400003f30fcc007032
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 3586353567
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300cb001c0f70fc00000fc00043f2
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 3586385567
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb03d00c800100000fcc3f3001
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fff20fcb3f23fc8c33
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 3586393567
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc3f230ccff3cff703dc3f43fc00000fc0004032
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 4872641567
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc038ff2ffc8c330fcb00100cb0fc00000fc00073f2
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 4879041567
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040320c073013c070fc00070c000000c003f3001
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33303cff2ffc83f203cb0f2cfcb00e
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 4888641567
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c01f00400100000fcc3f3001
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333fff20fcb3f23fcb00e
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 4895041567
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e30cc03200000fc00043f2
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 4904641567
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333fff2cfc8ff2c0fb0323004032000400003f30fcc0043f2
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 4920641567
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e30cccc100000fc0004032
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 4927041567
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cf3fe30ccff3c0f80320fc83fc00000fc00070fe
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 6146249567
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330dfc0430dcc070010c04f01c3f3cc003f30c000000c03300001
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf30cc033c0cf00f3fc83f2cfc80f2fc34032c3cbff2
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 6146265567
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330dfc0430dcc070010c04f01c3f3cc003f30c000000c03300001
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf30cc033c0cf00f3fc83f2cfc80f2fc34032c3cbff2
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 6146273567
noncomputable def c989tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f33c03f03fc03303cc000000c0c3003c0
noncomputable def c989tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203cb30d3c37f0d3c07f01c004301cc0430d
noncomputable def c989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c989tll c989tlr
noncomputable def c989trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccc3303cf0f3ffc80330fcb3f23fcb033
noncomputable def c989trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccfc03cc0f033fccf
noncomputable def c989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c989trl c989trr
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c989t⟩
theorem c989tll_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tll.values = true := by
  decide +kernel
theorem c989tlr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tlr.values = true := by
  decide +kernel
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c989tll c989tlr (by decide +kernel) c989tll_closed c989tlr_closed
theorem c989trl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989trl.values = true := by
  decide +kernel
theorem c989trr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989trr.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c989trl c989trr (by decide +kernel) c989trl_closed c989trr_closed
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 6146289567
noncomputable def c990tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23c4cf53d600458001f5801166acbd608f127d4f58000259d3aa40000000040000059d61000008001ea923c48007d60
noncomputable def c990tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000048a002203eb8c4008d97ae310001ab3ad1411e00fab2500233d59dc000000022010000eb0880411e6a7ab25
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2314561392) c990tll c990tlr
noncomputable def c990trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1160000c1fe2700000e0e2cc00003838f12000307c11e6acb4ea000003d62480003a758920478001d3a80448000383
noncomputable def c990trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x389c6a7a9db0023674d95c044eace9dbe27003ea76c1166acec4f8f133d5b0be2cc1f565bb8b313d596ec0088007657
noncomputable def c990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2457962114095) c990trl c990trr
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631071882) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd4f403ea7ab1f56b3ad3d4cfa9d9d3d59dab2c0038000), (unpackWindows 6 3 5 0x11e001104591e240020000), c990t⟩
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tll.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlr.values = true := by
  decide +kernel
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2314561392) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990trl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trl.values = true := by
  decide +kernel
theorem c990trr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trr.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2457962114095) c990trl c990trr (by decide +kernel) c990trl_closed c990trr_closed
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631071882) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 6146297567
noncomputable def c991tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3004001c0043fc03f30fccff0fc00f033c0330000003030c0f303fc0
noncomputable def c991tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33200cb0323c3430dcc37f0d303400dc034f010c07301fc07c0d
noncomputable def c991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c991tll c991tlr
noncomputable def c991trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0f333ccf330ccf33303cf033ffc8033cfc80f2c3c83f23fc8c33
noncomputable def c991trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cf3c3c30fcc3f00f3fcc00f303c0cf
noncomputable def c991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c991trl c991trr
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991tll_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tll.values = true := by
  decide +kernel
theorem c991tlr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tlr.values = true := by
  decide +kernel
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c991tll c991tlr (by decide +kernel) c991tll_closed c991tlr_closed
theorem c991trl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991trl.values = true := by
  decide +kernel
theorem c991trr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991trr.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c991trl c991trr (by decide +kernel) c991trl_closed c991trr_closed
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 6146313567
noncomputable def c992tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfe5b5ade688f96d6b79a0fe5a5ade683f9604b79a23e5812de688f9696b79a0fe58009e688f9600279a00020009bac000000004000007313b9c0001cc4ef101170009e68
noncomputable def c992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x189dce08002000058a047cd6f30b4008813cf39000fcaf3ce407f25bcc2d047c96f30b407f013cc2d01dcde579a00000002201047c04f30b407f35bcc2d
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31985327720) c992tll c992tlr
noncomputable def c992trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfe5a5bcd573f96d6f355c0773798d4f045c000349c0772798d4f3f9604f355fcbd00004838bb4000120c07f37955f2047c00257c807f27955f20116000120e3e58000d27
noncomputable def c992trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xede627ec008b7989fbf2f4d6b5bcc003a7989fb00229e627efcbd00096f3f2f404b5bcceed25bcae3000fcc4dd7ceed013cae33bb4d6f2b8fcbd25ad6f3
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281740127) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276050) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x35bc4b7804f1bcc27986f2a9e57989b5ad4b5a04b40048000), (unpackWindows 10 3 5 0x11f00fe002208b807747cb3f96001c0020000), c992t⟩
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tll.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlr.values = true := by
  decide +kernel
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31985327720) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trl.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trr.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281740127) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276050) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 6146329567
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333dfc0433dcc070010c04f01c3f3cc003f30c000000c03300001
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf30cc033c0cf00f3fc83f2cfc80f2fcf4032c3cbff2
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 6146345567
noncomputable def c994tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40fcc3f0cc000000c0c303cc0
noncomputable def c994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf733d3cf7f010c073013c0433d
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c994tll c994tlr
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f00fc0ccc33303fff2cfc8ff2f3c80f2c3c8cf20fc8033
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tll.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tlr.values = true := by
  decide +kernel
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 6146353567
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30001f0ff00001c0ff300fc00ff0c3fccc303c0c00c30300c00000000c03030000fc
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f2003cb00f2f0cf7033d30cf40032fcc0733013cc07c301c0c04c3010cc04033d
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc033000cf00333ffc83ff2cffcbfff233fc80ff2c3fc8c3f200fcb03f2f0fcbcff2
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3c30cfcc33f33cf3033c300fcc03f000f0c3cf30f33003fc0cf
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 6146369567
noncomputable def c996tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c0f003cc0c3300ccc0cf30030c0cc30300c00000000c0303000cc0
noncomputable def c996tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00040301003f300fc00004cfc00ff000fc00cf0333c0c3f033fc0
noncomputable def c996tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50112) c996tlll c996tllr
noncomputable def c996tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf40f3dcfc04033dc0cf70f0133c07330130c04330103c043f01
noncomputable def c996tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc80ff2333c803f2c0fc8c0f2033c800f233cf40032c03cb0cf2
noncomputable def c996tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200509) c996tlrl c996tlrr
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c996tll c996tlr
noncomputable def c996trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c0fcf0cf3303cc0cf3333cc3033003cf003333fc80033300cf00f3
noncomputable def c996trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3c330fcc03c030fc0c3f000f3003ccff303fcf0ff30003c300f
noncomputable def c996trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c996trll c996trlr
noncomputable def c996trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0ccf3033c30cfcc33f3f0f0033ccf0f03c3f0f0f0fc3f00cf
noncomputable def c996trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcf03f3f0fcf33f3cc3cf0cf3c03cf0f33f3ccfc0f3f33cf
noncomputable def c996trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52431) c996trrl c996trrr
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209679) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c996t⟩
theorem c996tlll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlll.values = true := by
  decide +kernel
theorem c996tllr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tllr.values = true := by
  decide +kernel
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50112) c996tlll c996tllr (by decide +kernel) c996tlll_closed c996tllr_closed
theorem c996tlrl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlrl.values = true := by
  decide +kernel
theorem c996tlrr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlrr.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200509) c996tlrl c996tlrr (by decide +kernel) c996tlrl_closed c996tlrr_closed
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trll.values = true := by
  decide +kernel
theorem c996trlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trlr.values = true := by
  decide +kernel
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c996trll c996trlr (by decide +kernel) c996trll_closed c996trlr_closed
theorem c996trrl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trrl.values = true := by
  decide +kernel
theorem c996trrr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trrr.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52431) c996trrl c996trrr (by decide +kernel) c996trrl_closed c996trrr_closed
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209679) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 6146393567
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x22017797e0013ccad0022e00009e68f2fcb00009e68047cb00009e687797a00009e68000004f333bc401dda0012de5001dde4f333bac00000000001000000400009bac745de4f333bac745da0012de50
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1dde0012d5f2745de0012d5f27797e000095f2000040000058a00000001378920023e000095f23ba2e025bcf698ba2e025bcf698bbcb0013cf69000110013cf393bbcb0013cf69000ee025bcf6900000e6677382
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2465312525485) c997tll c997tlr
noncomputable def c997trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3bbcb00009d378bbcb00009d370022e00000d27f2fcb00000d27047cb00000d277797a00000d278f97a00000483045da000004830008b000004833ba2ee66778fa8ba2ee66778fa5f97a00000483f2f5a00000483
noncomputable def c997trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x8bbcb027999fb00011027999fb8bb54000096f3745da0013ca673bb54000096f33bbcb027999fb01dd14f33375f745d14f33375f000110000975f3ba2e02799d4f8ba2e02799d4f000074f33375f01dda0013ca67
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022243741007) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1026067757306) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x13c027994f3330012d0000900000), (unpackWindows 21 4 5 0x23e745de01dde7797e745da01dda7797a745d101dd1000118ba2e3ba2e0022e000ee047cb8bbcb3bbcbf2fcb000070000400000), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 3) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 3) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 3) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2465312525485) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 3) c997trl.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 3) c997trr.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 3) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022243741007) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 3) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1026067757306) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 11272641567
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00e0c38c33030403200000fc00043f2
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 11304641567
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fc8cc1f304032000700100000fcc3f0c01
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff3e30ccccf0cfb33e3fcbff2c0f8f3e
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 15115841567
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb00100cb0fc0003c3c03f0001
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fccce3fcbff2c03bcce
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 15131841567
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbffc000403203f3cfc0003c3cfcf03fc
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33ccff333fcc330c38cce3f38f33
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 15141441567
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cfe30cc0010003c3c03f0032
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 15147841567
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20004032f0c8cfc0003c3c03f3cfc
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc33f0ccffe33fbcfe0ffbffe
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 15157441567
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff83f233f8c3300043fcfff00fc0003c3cf3f0032
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 15163841567
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8cfe0ff8c3300cbffc00040fc0003c3cf3f03f2
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 15167041567
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf01000c8fffc3cff03ffc0000430fc3c3f0f03c000000fc0003f033fc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff03fcc30ff0cffc0ffe0fff803fe03fc830fe0cff83033
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 16386249567
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dc004c01f0070fc000300003f0001
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fcff2c0c83f2cfcbff2
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 16386257567
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c3300cb001f0370fc00000fc00043f2
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 16386265567
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff200cb001f0370fc00000fc0007032
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 16386273567
noncomputable def c1010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc004c0103f30fc00073c03f03cc00000cc00f03fc0
noncomputable def c1010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d333430dcc34f0dfc04c0d0c073013c07c0d
noncomputable def c1010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1010tll c1010tlr
noncomputable def c1010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc33cfc8ff2ffc80f2c3c80323f37fcdc0c83f2
noncomputable def c1010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3ff3ffc0fcc3fc3cc3f3cfcf0ff
noncomputable def c1010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1010trl c1010trr
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tll_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tll.values = true := by
  decide +kernel
theorem c1010tlr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tlr.values = true := by
  decide +kernel
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1010tll c1010tlr (by decide +kernel) c1010tll_closed c1010tlr_closed
theorem c1010trl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010trl.values = true := by
  decide +kernel
theorem c1010trr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010trr.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1010trl c1010trr (by decide +kernel) c1010trl_closed c1010trr_closed
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 16386297567
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0320fc8c330034c0d00000fc0007c0d
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 16386313567
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f007c0d00c800100000fcc3f3001
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc33cfc8ff2ffc8c3f
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 16386329567
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0320fc8c330004c3d0003c0003f3c3d
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 16386337567
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fcff20fcb3f2ffc8032f007c3d000400003f30fcc007032
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 16386393567
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f230cfc3d00000fc0004032
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 17672641567
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff038ff2ffc8c330fcb00100cb0fc00000fc00073f2
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 17685441567
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc800100c83323cf00fc000030030f03fc
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccffff38c33fc380cef338f33
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 17695041567
noncomputable def c1018tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30100c8ffcfff000133f3cfc00000c003f03fc
noncomputable def c1018tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc38ff2ffcbc0e33cbcf20ccbf3203c83f2
noncomputable def c1018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1018tll c1018tlr
noncomputable def c1018trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc330f38fceff38333
noncomputable def c1018trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3fffccc3ff0fff3f
noncomputable def c1018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1018trl c1018trr
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018tll_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tll.values = true := by
  decide +kernel
theorem c1018tlr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tlr.values = true := by
  decide +kernel
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1018tll c1018tlr (by decide +kernel) c1018tll_closed c1018tlr_closed
theorem c1018trl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018trl.values = true := by
  decide +kernel
theorem c1018trr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018trr.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1018trl c1018trr (by decide +kernel) c1018trl_closed c1018trr_closed
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 17704641567
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333ffff2cfc8ff2f0fb032f004032000400003f30fcc0043f2
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 17717441567
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32fff00010c07cfc0ff00fc00003c033f0ffc
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc33f0ccc3f0ff8ffe0fcbc3ef3fbffe
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 17727041567
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3e30cc03200000fc00043f2
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 18965441567
noncomputable def c1022tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0f3c00003000cf3f3c
noncomputable def c1022tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce0fc80ce3338332fff000100c80f2
noncomputable def c1022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1022tll c1022tlr
noncomputable def c1022trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc333f3bfce30ccf33
noncomputable def c1022trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1022trl c1022trr
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1022t⟩
theorem c1022tll_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tll.values = true := by
  decide +kernel
theorem c1022tlr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tlr.values = true := by
  decide +kernel
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1022tll c1022tlr (by decide +kernel) c1022tll_closed c1022tlr_closed
theorem c1022trl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022trl.values = true := by
  decide +kernel
theorem c1022trr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022trr.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1022trl c1022trr (by decide +kernel) c1022trl_closed c1022trr_closed
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 18975041567
noncomputable def c1023tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00000c003f3cfc
noncomputable def c1023tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff383ce3f380f20c040320cc83f2
noncomputable def c1023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1023tll c1023tlr
noncomputable def c1023trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33f0cc3333ccccf3
noncomputable def c1023trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c1023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1023trl c1023trr
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023tll_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tll.values = true := by
  decide +kernel
theorem c1023tlr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tlr.values = true := by
  decide +kernel
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1023tll c1023tlr (by decide +kernel) c1023tll_closed c1023tlr_closed
theorem c1023trl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023trl.values = true := by
  decide +kernel
theorem c1023trr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023trr.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1023trl c1023trr (by decide +kernel) c1023trl_closed c1023trr_closed
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 18997441567
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2fff00010c07cfc0ff00fc00003c033f0ffc
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc330ff8ffefff8c3f
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 19007041567
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f20ff830100c80f233f3cfc00003c003f0001
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3ffff8c33f0cfc3f
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22786257567
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0320fc8c3300340cd00000fc00043cd
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 22786337567
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7c3d33f7cfd000700100000fcc3f3c01
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffff230cccff0fcb3f2fff4032c0c8ff2
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 2306241587
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x103c04c3fc03ff0cffc003f0c0fc000000fc0300f003fc
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ff30ffcc30cf0c3cc03f300fc80ff20c0cc33f3
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 3586249587
noncomputable def c1029tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f003c03f33c000000c00f00fc0
noncomputable def c1029tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34f01c034301cff0001c007301
noncomputable def c1029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1029tll c1029tlr
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333f3f3c3cc3f33fccc330fcb3f203cb0cdcf34032c3c80f3
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1029t⟩
theorem c1029tll_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tll.values = true := by
  decide +kernel
theorem c1029tlr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tlr.values = true := by
  decide +kernel
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1029tll c1029tlr (by decide +kernel) c1029tll_closed c1029tlr_closed
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 3586257587
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bc55f093192f157c24c40000002201000157888057860000b2500080026ab178626af8580000000040000026af10065880026a730cb0000201
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x458135c3fc49604d70fc0458000483000004d5e4f0cb013579300089abd62978926af5c292f0002595596200003820008000162ac438000483
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600221718101) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9abc0048000), (unpackWindows 10 3 5 0x24bc1178c32cbc49786624b0116cb100020000), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600221718101) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 3586273587
noncomputable def c1031tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0f033c000000c0c300fc0
noncomputable def c1031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc03430dcc34f01c004301cc0400d
noncomputable def c1031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1031tll c1031tlr
noncomputable def c1031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330fcb3f200cc0f20f373cd00cb0f2
noncomputable def c1031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c00f0fcf3f33fccc0f
noncomputable def c1031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1031trl c1031trr
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1031t⟩
theorem c1031tll_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tll.values = true := by
  decide +kernel
theorem c1031tlr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tlr.values = true := by
  decide +kernel
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1031tll c1031tlr (by decide +kernel) c1031tll_closed c1031tlr_closed
theorem c1031trl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031trl.values = true := by
  decide +kernel
theorem c1031trr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031trr.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1031trl c1031trr (by decide +kernel) c1031trl_closed c1031trr_closed
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 3586289587
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c34cc0d30c34c00d03c04000d030340cfc03f0000fc0cc0000000c0003c000fc000001
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c3ccf0cf3c03f30cccc3f330c33c303300fc80ff2000c8cccd30f34cfcd030c83c33
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 3586297587
noncomputable def c1033tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f33fc0003f0cfc0000000fc0c3f003fc0
noncomputable def c1033tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc004c0010c004000103ff30ffc33ff30001
noncomputable def c1033tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1033tlll c1033tllr
noncomputable def c1033tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303370f0d33c34c00d0fc073f0103c370f01ccc040f01cf0070c01330043c010cc04cf01
noncomputable def c1033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c1033tll c1033tlr
noncomputable def c1033trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0cccff20c0cc0ff2c0fc8c3f2c3fc8c0f2c3cc8cf32300c8cfcd000cb003203cc803f2
noncomputable def c1033trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cfcc03c30cf0cf3c3ff3c3fcccff3ccfcf03f330fcc33f303fcf3ff3
noncomputable def c1033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1033trl c1033trr
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0x330ccc00), c1033t⟩
theorem c1033tlll_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tlll.values = true := by
  decide +kernel
theorem c1033tllr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tllr.values = true := by
  decide +kernel
theorem c1033tll_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1033tlll c1033tllr (by decide +kernel) c1033tlll_closed c1033tllr_closed
theorem c1033tlr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tlr.values = true := by
  decide +kernel
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c1033tll c1033tlr (by decide +kernel) c1033tll_closed c1033tlr_closed
theorem c1033trl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033trl.values = true := by
  decide +kernel
theorem c1033trr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033trr.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1033trl c1033trr (by decide +kernel) c1033trl_closed c1033trr_closed
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 3586305587
noncomputable def c1034tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c040ffc0fff000010c3f003fc000000fc0003f033fc
noncomputable def c1034tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33233f3400320c0c8c3cd00334c0cd00f340fcd
noncomputable def c1034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1034tll c1034tlr
noncomputable def c1034trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c0cc30f33c3cc0ff203cc83f3200fc83033
noncomputable def c1034trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00f3c33cf03f3cfff33cfcc0ff30ffcc30cf
noncomputable def c1034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1034trl c1034trr
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1034t⟩
theorem c1034tll_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tll.values = true := by
  decide +kernel
theorem c1034tlr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tlr.values = true := by
  decide +kernel
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1034tll c1034tlr (by decide +kernel) c1034tll_closed c1034tlr_closed
theorem c1034trl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034trl.values = true := by
  decide +kernel
theorem c1034trr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034trr.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1034trl c1034trr (by decide +kernel) c1034trl_closed c1034trr_closed
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 3586313587
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd30f34cf0d33034c30d30334000103c0400fc000000fc0033f0c00d
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf0fccc03f30f33c30330f0cc03f2000c80c3203fc83333
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 3586329587
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fc0f033c00000c003300fc0
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0100f703dc004301cff0ffc0007301
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1036tll c1036tlr
noncomputable def c1036trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0f20fcb3f2cff403203f70fd0ff40f2
noncomputable def c1036trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cfcfccff3303f0cf
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trl.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trr.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
