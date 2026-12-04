import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c949M : Machine 4 := unpackMachine4 7739468897
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cccfffc030ccff3c3ff30fc3c3f3f0fccc3fc300ccc3f030000c030300f0c03f30
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc8ff323c0c8f3fd3fff4fc32033f400fd3c3f4303d0ff3000f10f0f4fcfd
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcfe033f8fcfe3c3fbff3e003fbf0fefccfbfc3e0ccfbf03e03fc8303e0f0f83f3e
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3033cc30f33c3ccccf3003cfffeffff80ffe3cffbf3fe0fff8cc0f
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 9019468897
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7cf1fcc40f1ffc4c31f0c4ccc00c3c303f30f31
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3fffe0ff8ffec03fc3e33fbc32f3f7ffd0fcbcfe
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 10299468897
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd30cbcfd30f4cfd3ff4ccc3f33cf000c3c30ffc00f1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf3ffbffec03ccfef3f83f23ccbf32f0f83fe
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 14139468897
noncomputable def c952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5da002e911ad6800ba44bb5a002e912f4b800018000000000600a9380001806d2e0000600003ae31a3c
noncomputable def c952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118bce0a97a0003cdd01520000e09ada0003cdd0000000ca04002800048d0152000e676eda0003cdd
noncomputable def c952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1051059075652) c952tll c952tlr
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e805c6f1eeda0000bafa5e80002ebe97a000b8e66b68002e39aeda000b8e66b680002ebe97681716d26b5a05c5b4aed681716d2000a05c6299b4c800058ebd3200016380002e317960152002e338f4b81716d2
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728399611278) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x5c6205c40058000), (unpackWindows 12 3 5 0x3d2f4bd2eda35b401e94bb6ed6b5ad0152001c0028000), c952t⟩
theorem c952tll_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tll.values = true := by
  decide +kernel
theorem c952tlr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tlr.values = true := by
  decide +kernel
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1051059075652) c952tll c952tlr (by decide +kernel) c952tll_closed c952tlr_closed
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728399611278) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 15419468897
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4ffd30f40f1c3c4cfd30c4fccff30ccc00c3c30f333c31
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3fffffb3fe3ffb03ff3fbc3e33f8ff20fcb3f2ffc83fe
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 16699468897
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f0c83f2f3f4c3d33f4c3203c4fccff30ccc00c3c30f3330f1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3fffffb3fe3ffb03ff3fb0fe33fbc3effc8c3e03f83fe
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 20539468897
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff4c3d3f300f133f4ff0ffc0cf000c3c30f3c0ccc
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3ffbffec0fccfef3f83f2fff7c32f0f83fe
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 21819468897
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd3fc7ff130f40f133c4ccc00c3c303f33cf1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3ffbffec0fccfef3f83f2fff7c32f0f83fe
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 7739468997
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffd3c3f4fcfd0c0f43fcc003c43c3dfffc3ff30fcfc00c30000c3f030ff0c033cc
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f3fffbfffe03ff833fefcff83ffe3c3fbfc3effcf80ff23f0c8ff32fc0f8fcfe
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 20539468997
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd0f3f403f10c0f430fd0cf303fcc000c3f030033c000f1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe03cfc3cfe00ff833fe3fcf830fe03fc8f03efc0f8f0fe
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 2619469097
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31fff303130c7cfc00c3c3033f0ffc
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfdcff70fdc3c703d30f4cfd
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fbc3e03fbff20fcb3f23fc8c3e
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cffef3f83fecffbffe
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 3899469097
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1520000e0b33b0000382000a0001234054800389dccec000e27733c800b9bc3cf2002e752763800018000000000600a938000180000eb7be6d00000003281
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27998000b2f01e605becff33b000b7c69e6605bf3680798175cda000a05bde98f3b000babe2a62000163a768800058e0000b7bda58054800b7c6
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64934786) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x5bde05bc0058000), (unpackWindows 9 3 5 0x66793cf399da79980f30152001c0028000), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64934786) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 9019469097
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001234054800399ddb771ac6f50003c6b1bd43b771ac6f5000000032813b76b8c6f50edd800bbc4db76002ef136dd800018000000000600a938000180000eb8c6ef36ddae31bd4
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb6600016380002e31796000158d4e080548000382000118bce08a99800058edb771ae1b74003c6b86dd3b771ae1b74eddae386dddb760061b74003ae386dddb76b8e1b75bb680039ed
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021531227869) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da05c7789bb68171de26eda002e33b6ddd6358b60152002e339bb68000de2000f58d62d8eddc6358b6db7718d62db6dd81718b6000a05c6298edd81718b6000f18d62d8eddd6358b6
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ef58d711dbbbd635c4701ef18d711c07b8171c476eee05c711dbbbc635c476edb1ac6bb9bb6ae31aee01db1ac6bb9bb6d635de26edb18d7788076d635de201dab8c6bb9bbb8000c2f
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31883222498) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74128030) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d631ac6b15c6205c40058000), (unpackWindows 8 3 5 0xdb7676edbb680ed0152001c0028000), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021531227869) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31883222498) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74128030) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 10299469097
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0fff030fcfcfc3fff00f3f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff20c0f8ff323f0c8f33200fc8f3fd3fff4f0fd0c0f43c3d3f3f4f032
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c962tll c962tlr
noncomputable def c962trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfe0cff80cfe3c3fbf0fe3f3f83f3effcf8333e0f0fbfc3efccf800fe
noncomputable def c962trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf3cc3cff0f3f33ffffe3c03c3ffefcff80ffe3fff8fc0f
noncomputable def c962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c962trl c962trr
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962trl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962trl.values = true := by
  decide +kernel
theorem c962trr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962trr.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c962trl c962trr (by decide +kernel) c962trl_closed c962trr_closed
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 14139469097
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf7cb7adbf4cdf2deb6fd0003b7adbd43df2b8b6fd337cae2dbf4000eb8c6ef0f7c800bbc400000000600a938000180cdf2000060337c800bbc4
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdeb6a78a99800058ecdf600016380002e3179601520000e08000462f382000a0001234054800399dbe6e000f79400075b5382
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1eeb8b7b98003f5bd6de3df3d6f5b7b37cf5bd6de000f16f5b78f7cc5bd6de0152002e338f7c81716decdf205c5b7b37cc5bd6de
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ee05c731ef9bc5bdcb701efd6f72def9bf5bdcb7be6e00032bef9b8171cb701eedeb7b9af9bb7adee6be6e002e3b807bc5bdcb7
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271605542630) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672602278) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xeb7b16f571881716f5ab8b40058000), (unpackWindows 8 3 5 0xcdf27be6f9b80f70152001c0028000), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271605542630) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672602278) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 15419469097
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdfff4c3df0f4cfd3ff3c3100c3c3033f00f1
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 16699469097
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fef0f8cfef3f8ffe
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 20539469097
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f130f4cfdf3f0ffc00c3c3033f3ffc
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 21819469097
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd3ff00f100c3c3033f0c3d
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 23099469097
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fef0f8cfef3f8ffe
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 7739469197
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c0ccf3f33c0fcf00f30000c3f03000cc3f03c
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f400f1033c43ffcff3f033fcfcff3fffc
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03e3cfc80ff23ffc8f0f20fcf4f0fd3c0c8fcf2
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf03f3c0ccf0cff80ffe3c33cfccf
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 20539469197
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f130f4cfd33f0ffc00c3c300fc00f1
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff8ffefff8cfef0c83f2f0fbcfe
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 4990668817
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fef0f80fef0c8ffdfff703ef3f4c3d33f40f100c3c300fc43fd
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333cff3ffcfccff3cfffe33cf3fef3f83fe3ff83f3
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 6206668817
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c3c3003c00f1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333fc3230f4cfdf3f7c3e
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 7742668877
noncomputable def c973tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3c3300ccc3333000cc30330000c33030fc0c0c330
noncomputable def c973tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330c30c33c30c0cc30030c0c033300cfc033030c
noncomputable def c973tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c973tlll c973tllr
noncomputable def c973tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c7ccf10f3c73cf1033c70cf1fcc3000f1c03c4ccf1
noncomputable def c973tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd303f7c0fd3c3f4f33d0c0f4333dcccf7f33d
noncomputable def c973tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c973tlrl c973tlrr
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c973tll c973tlr
noncomputable def c973trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cbfcfd300cbc0320f3f73cfdc33f4ccfdf33f4fcfd
noncomputable def c973trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf2033cb0cf2333c8f0f2c03c8c0f2f03cbf0f2
noncomputable def c973trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c973trll c973trlr
noncomputable def c973trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf3ccfbf33e3033c333eff3cb303efc0fb333e
noncomputable def c973trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33ccccffc33c0ccfc333fcccf
noncomputable def c973trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c973trrl c973trrr
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c973t⟩
theorem c973tlll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlll.values = true := by
  decide +kernel
theorem c973tllr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tllr.values = true := by
  decide +kernel
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c973tlll c973tllr (by decide +kernel) c973tlll_closed c973tllr_closed
theorem c973tlrl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlrl.values = true := by
  decide +kernel
theorem c973tlrr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlrr.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c973tlrl c973tlrr (by decide +kernel) c973tlrl_closed c973tlrr_closed
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trll.values = true := by
  decide +kernel
theorem c973trlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trlr.values = true := by
  decide +kernel
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c973trll c973trlr (by decide +kernel) c973trll_closed c973trlr_closed
theorem c973trrl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trrl.values = true := by
  decide +kernel
theorem c973trrr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trrr.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c973trrl c973trrr (by decide +kernel) c973trrl_closed c973trrr_closed
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 7742668997
noncomputable def c974tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f0fd3f3f4303d0cc303f0c003c43c3d
noncomputable def c974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c974tll c974tlr
noncomputable def c974trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfbfc3efccf8ff323c0c8fc323cccbf03e
noncomputable def c974trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c0c0fff3fbf3feffff8f0cf
noncomputable def c974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c974trl c974trr
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c974t⟩
theorem c974tll_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tll.values = true := by
  decide +kernel
theorem c974tlr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlr.values = true := by
  decide +kernel
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c974tll c974tlr (by decide +kernel) c974tll_closed c974tlr_closed
theorem c974trl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trl.values = true := by
  decide +kernel
theorem c974trr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trr.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c974trl c974trr (by decide +kernel) c974trl_closed c974trr_closed
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 7742669197
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dfccf000f1033c7f03c000c3f03000cc0333c
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0cf0333cfcf23c3f4f0323c3cbf03e
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 9022668877
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf7c3d0cf7cf1c3c4cf130f7f31ccc4f31f03003030c3c300cc40f1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff0fbcf230f80cff0cbcfdc0cb0fdfcf40fd33f4cf2
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 9022668977
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d0cc40f100c3c30f030cf1
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc3e033cccf33cbcf233f7cfdf0c8c3e
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 9022669177
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f433d30f7c3d3cf4cf10cc40f1f3f0030f0c3c3cfff0ff1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333cffefffbccf33fbff2f0fbcf2f0c8cf23fcbcfe
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 10302668817
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4f0320c0f4f0fd00ff433f00ffc030f0000c3f0300f3c000f1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c3ffe3c33c0ccf0c3f83cfe03ccbf03e0ccf833fe
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 11646668817
noncomputable def c980tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f0ffcc3f0f0ff3c3fc30000c3f030030c3f330
noncomputable def c980tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8f3fd3fff4f0fd003c4303d0f0f4fcfd
noncomputable def c980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c980tll c980tlr
noncomputable def c980trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3feffcfbf0feff3fbfc3e3ccc8ff32fc0fbf33e
noncomputable def c980trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f0000c0c0f0cc3cf0cf
noncomputable def c980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c980trl c980trr
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c980t⟩
theorem c980tll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tll.values = true := by
  decide +kernel
theorem c980tlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlr.values = true := by
  decide +kernel
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c980tll c980tlr (by decide +kernel) c980tll_closed c980tlr_closed
theorem c980trl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trl.values = true := by
  decide +kernel
theorem c980trr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trr.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c980trl c980trr (by decide +kernel) c980trl_closed c980trr_closed
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 11710668817
noncomputable def c981tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce720002ad4055800399dce6a000e674000000328100000000600ab38000180cd4e0000600002800058d
noncomputable def c981tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d083b2e6d9cc1cecb9ce73073b2e400b41cecb905b2e73b2e6d9cb9cecb9ce72e73b2e416cc1cecb9
noncomputable def c981tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013405881) c981tlll c981tllr
noncomputable def c981tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce72003730739cb610cb94672003730416cb610cb9b673083b2e739cc20ecb90010d8432e6d9cb610cb9
noncomputable def c981tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd841c5f359800068e0001083900f39a8000382b67206c330739c81b0cc101560000e08ab9800068e
noncomputable def c981tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37716954305) c981tlrl c981tlrr
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97913990329) c981tll c981tlr
noncomputable def c981trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe73ad6ed9c81b0857ce7206c215f39a800d84f0001073ac8c00281b082f0156003613d19c81b0857
noncomputable def c981trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x110739d9ed9cb9ce767ce72e739d9c16cb9ce7670010e739d9c00b39ce7670232e739d9d19cb9ce767
noncomputable def c981trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69004123) c981trll c981trlr
noncomputable def c981trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2330839d9c004420e767002d0839d9ed9cc1ce76702330739d9c16cc1ce76746730739d9f39cc1ce767
noncomputable def c981trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce72d841d9d19cb610767b672d841d9c08cb61076746730839d9ed9cc20e767ce730839d9c16cb610767
noncomputable def c981trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97913988967) c981trrl c981trrr
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3021793127) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60615459) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd8400d8420e839ce7380068000), (unpackWindows 11 3 5 0x19ce6d9ca33905b2046400b6735015600200028000), c981t⟩
theorem c981tlll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlll.values = true := by
  decide +kernel
theorem c981tllr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tllr.values = true := by
  decide +kernel
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013405881) c981tlll c981tllr (by decide +kernel) c981tlll_closed c981tllr_closed
theorem c981tlrl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlrl.values = true := by
  decide +kernel
theorem c981tlrr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlrr.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37716954305) c981tlrl c981tlrr (by decide +kernel) c981tlrl_closed c981tlrr_closed
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97913990329) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trll.values = true := by
  decide +kernel
theorem c981trlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trlr.values = true := by
  decide +kernel
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69004123) c981trll c981trlr (by decide +kernel) c981trll_closed c981trlr_closed
theorem c981trrl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trrl.values = true := by
  decide +kernel
theorem c981trrr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trrr.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97913988967) c981trrl c981trrr (by decide +kernel) c981trrl_closed c981trrr_closed
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3021793127) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60615459) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 11966668817
noncomputable def c982tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c8fffd3c0c8fcfd0c0f43c3d3c3f4f3fd
noncomputable def c982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c982tll c982tlr
noncomputable def c982trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffbf0feff3fbf33e3fccbf03eff0fbff3e
noncomputable def c982trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f0000c0c0f0cc3cf0cf
noncomputable def c982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c982trl c982trr
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c982t⟩
theorem c982tll_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tll.values = true := by
  decide +kernel
theorem c982tlr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tlr.values = true := by
  decide +kernel
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c982tll c982tlr (by decide +kernel) c982tll_closed c982tlr_closed
theorem c982trl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982trl.values = true := by
  decide +kernel
theorem c982trr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982trr.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c982trl c982trr (by decide +kernel) c982trl_closed c982trr_closed
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 12030668817
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbe72e73b2e405bb9cecb92df2e73b2e4002c20eba1000ae73ae84002c1ceba1ce720002ad4055800399d00010720a04002800058d0000000ca0400000001802ace000060335380001800000e720a0739a800399d
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb7c81b0cc1be72003730739c800dcc1be72d8432e405bb610cb92df2d8432e739cb610cb9be73083b2e405bc20ecb92df3083b2e6f9cc1cecb9016f073b2e4b7cc1cecb9ce73073b2e739cc20ecb9
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546764078265) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b9ce75fbe7206c215f39c81b08570156003613c0003610717000a06c20bf39a800d84f0001083900f359800068e0000e73900f39a8000382ce7206c330405580003822ae60001a3800039ce717
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339cb6107672df2d841d9ef9cb610767be730839d9c05bc20e7672df30839d9f39cc20e767be730739d9c05bc1ce7672df30739d9ef9cb9ce767016ee739d9cb7cb9ce767ce72e739d9f39cc1ce767
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740091743) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271827328193) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd8400d8420e839ce7380068000), (unpackWindows 8 3 5 0xce737ce4b7c80b7ce6a02ac0028000), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546764078265) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740091743) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271827328193) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 12350668817
noncomputable def c984tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9cc1cecb94e73073b2e539cb9cecb9ce720002ad409cb9cecb9ce72e73b2e4002800058d0156000e677353800018000000000600ab380001800000000ca0739a800399d
noncomputable def c984tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4c1cecd901560000e0b39c81b0cc1ce72003730409c81b0cc10012e73b36539cb610cb9ce72d8432e739cc20ecb90273083b2e539cc20ecb90012d8432e539c800dcc1
noncomputable def c984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546772466873) c984tll c984tlr
noncomputable def c984trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339c81b08570012e739d9f39a800d84f000a06c20bc055800d84f4e7206c215c00036107170000e73ac9c000420e4832ae60001a3b359800068e0000e75920c00041ceb27
noncomputable def c984trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x139cb610767ce72d841d9f39cc20e76702730839d9d39cc20e7670272d841d9d39cc1ce767ce730739d9c004c1ce7674e72e739d9f39cb9ce76702730739d9c004c20e767
noncomputable def c984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42070763367) c984trl c984trr
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546166592386) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd8400d8420e839ce7380068000), (unpackWindows 8 3 5 0xce729ce409ce735015600240028000), c984t⟩
theorem c984tll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tll.values = true := by
  decide +kernel
theorem c984tlr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlr.values = true := by
  decide +kernel
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546772466873) c984tll c984tlr (by decide +kernel) c984tll_closed c984tlr_closed
theorem c984trl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trl.values = true := by
  decide +kernel
theorem c984trr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trr.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42070763367) c984trl c984trr (by decide +kernel) c984trl_closed c984trr_closed
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546166592386) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 12414668817
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc0f3f0fcfc0fcf03c3c3f0f0ff3c0ff303ccc3f3303f0c000303c0c3f030ff0c3ff30
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc83c323f0c830320fff4fffd3c0c833fd0f3f4fcfd0c3f400f10c0f43c3d3c3f4f3fd
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffbfcfe3cffbf0feffcf8f0fe3f3fbf33eff0f8f33efc0f83f323fcc8f03e3f0f8ff3e
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf0ff3cfccf3c33c3ccf0cf3c3f0f0cc3c0f0f0303ffffe000cc0c3300c3c30cf
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 12606668817
noncomputable def c986tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f1ff3c3f3f0fffc3ff30003c3fc30000c3f030fccc3f0f0
noncomputable def c986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3323fcc8fffd3c0c8fc320f3f4fcfd0f0f430fd3c3f4f3fd
noncomputable def c986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c986tll c986tlr
noncomputable def c986trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3feffffbff3efc3fbfcfe3ccfbf33efc0f8fc3eff0f8ff3e
noncomputable def c986trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cf0cf0f33cfccf0cc3c3f0f030cc0c0f00c3c30cf
noncomputable def c986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c986trl c986trr
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c986t⟩
theorem c986tll_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tll.values = true := by
  decide +kernel
theorem c986tlr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tlr.values = true := by
  decide +kernel
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c986tll c986tlr (by decide +kernel) c986tll_closed c986tlr_closed
theorem c986trl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trl.values = true := by
  decide +kernel
theorem c986trr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trr.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c986trl c986trr (by decide +kernel) c986trl_closed c986trr_closed
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 12670668817
noncomputable def c987tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c987tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c8fffd3c0c8fcfd0c0f43c3d3c3f4f3fd
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c987tll c987tlr
noncomputable def c987trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffbf0feff3fbf33e3fccbf03eff0fbff3e
noncomputable def c987trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f000cc0c0f0cc3cf0cf
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c987t⟩
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tll.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlr.values = true := by
  decide +kernel
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trl.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trr.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 19134668817
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcfdf0c8c3d00c3c3003c4cfd
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 20542668897
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffdf3f43fd30f40f10fc4cfd3f33ff00f303f000c3c303fc3fcc
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcffefff8cfef0cbc3ef3fb0ff
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 20542669097
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3233f7cfdf0fbffc03c43fc00c3c303ff0c3d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 21822668817
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd0fc4c3d00c3c3003c4cfd
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffef0f8cfef3f8cff
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 23102668837
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x548003b9d000a00012371a6800048d7eb0002f5530fd0175c4c3eb0002f5500000003281d61ebacf51358d0000c2c000ebacf511a93800018000000000600a938000180c6b0000060007d0175c4c
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152002eb7f4d4800badf0000bace25cfac56717ea7eb159c5fab58d2eb38b7000a05d6698a9b800058e6a6e000163b4d48000382d634000db840548000382000159c4e0b1a681759a6
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3630455339933) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2eabacc0058000), (unpackWindows 12 3 5 0xd63587e807d3f583eb1ac3f1a6e9a90152001c0028000), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3630455339933) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 23102668937
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcfd0f0f4f0fd003c433cc0ff30303dfffc3ff30fcfc00c30000c3f030ff0c00f0c
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3f3fc0fffffffbf3fe0fff8f0ffffcfbf03eff0f8ff323c0c8fc3203fc833fe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 23102668957
noncomputable def c994tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xb6300ba1f2d8df7687c3e575f99d0f94b7e674ae52df99d2b95d7e674b6300ba17001d7454343e12d76112d6c0003000000000c0091c000300ae500048b001df7685c
noncomputable def c994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2dac04ad9500f7e6b654fb5da2b8d3ed2e8ae36bb4ba2b8daed768ae34fb400eb6daed003adb4001150f1d005000243452400cf1d0007683c7403d762d85
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c994tll c994tlr
noncomputable def c994trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xfb5d7e39aaed75f8e68fb4b7e39a00f5d18548fb4b5e362aed2df8e6adac000b0e0052d74498001d5c7021490001c0800113470224f0002c3abb4001b4a
noncomputable def c994trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xfb5f75fafaed7dd7ebcfb402dfaf14900b5cfc001f7573faed00b7ebc03dd7ddb6b6b75f76d803cb7ddb600f7dd968adadf765a2b6b2df76d8001744d17
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 196159399330) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 196192349589) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x75f2df7dd2d75d100b000), (unpackWindows 7 2 6 0xaed3edb6b00f149005000), c994t⟩
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tll.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tlr.values = true := by
  decide +kernel
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trl.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trr.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 196159399330) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 196192349589) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 23102668997
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cfffc0300c0f033ff30000c3f030ff0c3f3f0
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8fcfd3fff43c3d0ff3000f10c0f4f0fd
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3feff0fbff3e0cff80ff23fcc800f2033cbf03e
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcfcff03ffc0f3fffff8003f030fcf0ff
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 23102669037
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xffebe2ffc4effaf8bff1007fddf1ebcff7f77c7af3fdf8177ebcff7e0003ab007fc5f1ebc00000000600a938000180effa0000603fdfc5f1ebc
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xff7e000dbd40000003281000a00012340548003c9d3ffa002ff73bfe800bfdceffabbbff10003aef5fcc01fe05dfb50003be2ffec
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1099158192068) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ffb77c5ff8ffec5f17feeffb17c5ff8003ddf17fe2a7200016380028177aa600017acce0800045fb382efda0001638003c5f17fe
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xff7ebbbe3dc07fbe2f8f7ff7ef8be3dc07faeef8f70000f8bf67ffdf800bbb73ffa05ddffbbfe81777fe0000bbd665c054800bbe7
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4122864457726) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2eebbd6ef8c5f15ddef8bc0058000), (unpackWindows 8 3 5 0xff7e03ffbfe9ffd0152001c0028000), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1099158192068) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4122864457726) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 23102669057
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c8f0fd3cff4fffd0fff000f1000c3f0300cff0303d
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3cffc0ffffcff83ffefc0fbf0fe0cffbfffe
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 23102669097
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcf3ff03ffc3ffefc0f833fe3c3fcf0320c0f4f0fd0fff00030fc0c033fc003c40ff2
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 23102669157
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0fff8f0fffc0f8f03203fc833fe3c3f400f10c0f433fc000c3f0300fff00ffd
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 23102669197
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ff03ffff03e3c0c80ff20cff800f10c0f433fc000c3f0300fff0f0fd
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163
