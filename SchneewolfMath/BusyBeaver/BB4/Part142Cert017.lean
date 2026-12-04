import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c950M : Machine 4 := unpackMachine4 3267051477
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ccb033230cc8303230337c0cd00ccb00c1fccf000c1cccf00030c00f0333c3ccf0000d
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cfc033ffcf30033c33cfcf3cfccf30f3cf0cf3fc3c80cf3333ccfcf3
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 3267059477
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cb0cd00c830d003700dcc340c100043013cf003030f3c3cfcf30c1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcfc33fcf3033cccfc3cfcf203ccf320ccb332fcc8cf3
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 3267075477
noncomputable def c952tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04f3cfcf000133c0c3c00c0c303cc3c3c
noncomputable def c952tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd0f373cd0c3730dc30400dc0340cd
noncomputable def c952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c952tll c952tlr
noncomputable def c952trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0330ccc0f33ccbf32f0c8332cccbcf2
noncomputable def c952trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0cff3cc00f0c3f0cf
noncomputable def c952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c952trl c952trr
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tll_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tll.values = true := by
  decide +kernel
theorem c952tlr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tlr.values = true := by
  decide +kernel
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c952tll c952tlr (by decide +kernel) c952tll_closed c952tlr_closed
theorem c952trl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952trl.values = true := by
  decide +kernel
theorem c952trr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952trr.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c952trl c952trr (by decide +kernel) c952trl_closed c952trr_closed
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 3267091477
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d3cf00c1c034f3000c0c300cc0c3c
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333ff32c337c320ccbcf2
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 3267107477
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830dcc370cd030400d00c0c3c3cf300d
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333ff32f0c83323ccbcf2
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 3267115477
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333700d03043c1cc37ff030f3f3000c3c30f3c0f3c
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3ccc0f30c3fcf2ffc83323f37c32fcc8c33
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 3267131477
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cfcc33c33cf033cc03323c3c830cf303f400c1300f7303c000c330300ccf0f032
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 3267155477
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33010304f3cfcf3001f3c0c3c00c3c30fcc3c3c
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcfd3ff7ffdccf70fd00f703d0cf4cfd
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c957tll c957tlr
noncomputable def c957trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf3303cf0f3fccbcf20ccb3323cc8c33
noncomputable def c957trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffc3c0cf303fc0f3c3f0cf
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trl.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trr.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 3267171477
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf40c10f0703d3fc0c3c00c0cf00fc0f3c
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff203ccccf0ccbf320ff73fdf0cbcf2
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 4569443477
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323c040c100c800100c0c3c3cf0c01
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc3380f3333f00efccbcf2003b30e
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 4601443477
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323f07c320cc80c100c0c3c3cf0cc1
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcff80f3333f33effcb03e0cfb0fe
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 5827051477
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13ccf3f33c00304333c000c03030000f3333c
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbc3323c3cb0332c0334303200cc8c332
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf3ccfcf3ff3cfccf3033cf0cf3333cc3cf3
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc0cf0033f00cf3033c33cf
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 5827059477
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04f3cfcf000133c0c3c00c0c303cc3c3c
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb3cd00cb03203370cdc30400d0c343cd
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c962tll c962tlr
noncomputable def c962trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3f3c8033ccc8f32fcc8333
noncomputable def c962trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0cfc03c30fcc3f0cf
noncomputable def c962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c962trl c962trr
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962trl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962trl.values = true := by
  decide +kernel
theorem c962trr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962trr.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c962trl c962trr (by decide +kernel) c962trl_closed c962trr_closed
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 5827075477
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f0f0f3cfcf0cf000c0c303cc0c3c
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccb3cd03370cd0f37c32
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3f3cc0f3f3c80330ccf0f3
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3f0cf0c3f30f033cccf
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 5827091477
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x184cb0000d56a00025a7e08ce9c61369f8233a0000000c41c08024e0da7e06161338369f818402570000d1120000000031005339800369f307184c00da2df000090031171c0000000000c0183090000030024e6000da7cc0e60c0000da25
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x71a7e0623dc61c69f8188f01c60369f4e0d84ce0000d8570002400d1397d87180da7d38301c61f823713dc61300354e2f009380003611d339800000c0f000003107240c939800000c0f00001f823709d87187e08dc4f
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 252939213998339) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x69f80369f0036800c40000c0000), (unpackWindows 12 3 6 0x71870001c61c6007184ce6093987184d84ce00938e60c000240000), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 252939213998339) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 5827107477
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cbc3323c3cb0332c0334033230ccb00c1fccf000c1cccf000300c0c0333c3ccf000cd
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cf3f3cc3cf3cf3ccccf3033cf0cf3f33cffcf3
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 5827131477
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13ccf3f33c00304333c000c030300c0f3333c
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cc8f0f2fc3cb0332c03f4f03200cc8c332
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fcf3ccfcf3ff3cfccf3033cf0cf3333cc3cf3
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 5827155477
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f3cfcf00c133c0c3c00c0c303cc3c3c
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2ccc8f32fccbc32c3f43fdcff4332
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33cfcf3003c0f3c0cc333cccf0f3
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0cf0c3f30f3c3f0cf
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 5827179477
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29050003ba56514000ee97bde8ef89ec4f7a3be27b19de8ef89ec0000000c80409e8ef89ec4b3a3be27b28a48000180000000006020a4800018000120192673ace8ef89ec
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19d980777e2ef6601ddf8bbd60ef8dd24f583be37499d60ef8dd24f6601ddf892ca0ef8dc2eb283be370800000643824b2801df0a7aca0077c290266000de480960ef8dd2
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737314761769) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x960003a3f4f5801de8fd9dedf1beb3eb3b7c6facd3dedf1beb3ef7b7c6facc004df1beb3027b7c6facd948000050f6514000120c0000c874834b28000143d2cedf1beb3
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bd65f1bed3eb28000e17d3d65f1bed3ef7a3bbd93c0965f1bed367597c6fb4face8eef64f4f7a3bbd93c09e8eef64fef5801de8fc004806f64f4b3a3bbd93d9de8eef64f
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1775432596031) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818840724611) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xef800ee01900018000), (unpackWindows 17 3 5 0x77bd677a9ef7acea59d027bd6512ca3290ef58ceb13d6012c651548280048000), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737314761769) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1775432596031) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818840724611) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 8387043477
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c1f0c833c00c033030f0f3c
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 9667051477
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333fcf20ccbf32ffc830d03043c130f003003c03f03cf3c32
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 9667059477
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c83c10c34f3c00c0c3c0304332
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 9667091477
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc30df0c8f3c00c0c3c0304332
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 9667099477
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3c8332fccbff200c80c10c34f3c00c0c3c0007c32
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 9667107477
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c830d00c8f3c00c0c3c0304332
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 9667115477
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f3c030430d33c0ff000c0c303cc0c3c
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c33303ccccff3cbff2f0c8332fcc8033
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 9667147477
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320cf4032f0c830100c0c3c3cf00c1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 9667171477
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3c8332fccbff20cf40c10f04c3c00c00f03cf3c32
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 9667179477
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc33df0c8f3c00c0c3c0304332
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 9667195477
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc33df0c8f3c00c0c3c0304332
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 10953443477
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80f30cc83c1f0c8f3c00c0c3c0307f32
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 10966243477
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30ef3cbff203cfc320cc8f3c00c0c3c0307f32
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 10969443477
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccfffcbf32f3c830ef0c80c100c8f3c00c0c3c0004332
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 10985443477
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccfffcbf32f3c833ef0c8cc13f04f3c00c0c3c0304332
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 10998243477
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccfffcbf32f3c833ef0c80c10f04c3c00c00f03cf0332
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 11001443477
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c33ef3cbff203cfc320cc8f3c00c0c3c0307f32
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 12227059477
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd0c3430103043c130f0f3c00c0c303cc0001
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c03303cc30ffccbcf200cbc320ccbff2
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 12227075477
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203040cdf0c8c3c00c0c303cc0f3c
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c0f3f3cbff200cc00f
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 12227091477
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf00c10334f3000c0c300cc0c3c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 12227099477
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c040c10334c3c00c0c303cc0f3c
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff20ccbf32f3c8033
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 12227107477
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80c10334c3c00c0c303cc0f3c
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 12227115477
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34f3c03040cd33c0ff000c0c303cc0c3c
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f30c3cccfffc80330ccbf32f3c8333
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 12227131477
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80c103f4c3c00c0c303cc0f3c
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 12227155477
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80fdf0c833230f0f3c00c0c303cc00c1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00fffc803303ccc0f
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 12227171477
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3cf00c10f043f000c0c303cc0c3c
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff20ccbf32f3c8033
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 12227179477
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203043c103f4c3c00c0c303cc0f3c
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 14793443477
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32cc040c1c307f3cf3f3c3c00c0c3c3cf3001
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0ff33ffcfff03bf0e3ccbf32f3c80f3
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 14825443477
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0cbc01fc040c13cf3f3c00c0c3cf0f3cfc
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0f333ffcfff0f8f3efccbcf230fbf3e
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 16067059477
noncomputable def c998tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c04f3c00c0c3cf0f3f3c
noncomputable def c998tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334f0dfc37c0dc30700d303730d
noncomputable def c998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c998tll c998tlr
noncomputable def c998trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ccbf32f3c8332c0c8c32f0cb332
noncomputable def c998trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fff0ff33cfcf303fccff
noncomputable def c998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c998trl c998trr
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tll_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tll.values = true := by
  decide +kernel
theorem c998tlr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tlr.values = true := by
  decide +kernel
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c998tll c998tlr (by decide +kernel) c998tll_closed c998tlr_closed
theorem c998trl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998trl.values = true := by
  decide +kernel
theorem c998trr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998trr.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c998trl c998trr (by decide +kernel) c998trl_closed c998trr_closed
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 16067091477
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3c8332fcc80f3f337c0dfc34f3c00c0c3c0307c32
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 16067099477
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0034c0df03400100c0c3c3cf00c1
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3c80f333fc332f334032f0cbf32
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 16067131477
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3c3fff0ff3c3cbf03200cc80cf33c3f400c1fc0f7f03c000c3f0300ccf3f0fd
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 16067179477
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7f3d33f7cfd03043c100c0c3c3cf3c3d
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffffc80f333fff32fff7c320ccbcf2
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 16067195477
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3c8332fcc80f3f3f7c3dfcf4f3c00c0c3c0307c32
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 18627051477
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3323c337f0cdcc0c8333c000c3f030f00f000c1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fff03fcf0ff0cfff303f3c0cff033033cff03f
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 18627059477
noncomputable def c1005tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3010304f3cfcf0001f3c0c3c00c3c30fcc3c3c
noncomputable def c1005tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbccd3f37fcdcc370cd003700d0c34ccd
noncomputable def c1005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1005tll c1005tlr
noncomputable def c1005trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cfc33fccc0f33ccbf32f0c8332cccbcf2
noncomputable def c1005trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffcfc0ff30ffc3f3cff0ff
noncomputable def c1005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1005trl c1005trr
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005tll_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tll.values = true := by
  decide +kernel
theorem c1005tlr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tlr.values = true := by
  decide +kernel
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1005tll c1005tlr (by decide +kernel) c1005tll_closed c1005tlr_closed
theorem c1005trl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trl.values = true := by
  decide +kernel
theorem c1005trr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trr.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1005trl c1005trr (by decide +kernel) c1005trl_closed c1005trr_closed
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 18627075477
noncomputable def c1006tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1006tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2ccc8f32fccbc32f334fcdff34332
noncomputable def c1006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1006tll c1006tlr
noncomputable def c1006trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33cfcf3c0fc0f3f0ccf33fccf0f3
noncomputable def c1006trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc0ffccfcf3ffcff0ff
noncomputable def c1006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1006trl c1006trr
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006tll_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tll.values = true := by
  decide +kernel
theorem c1006tlr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tlr.values = true := by
  decide +kernel
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1006tll c1006tlr (by decide +kernel) c1006tll_closed c1006tlr_closed
theorem c1006trl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006trl.values = true := by
  decide +kernel
theorem c1006trr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006trr.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1006trl c1006trr (by decide +kernel) c1006trl_closed c1006trr_closed
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 18627091477
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33200304f0cdfc334f33c000c3f0300ccf3f33c
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fffc3fc33ff3cffff03ffc3cbf033033ccf0ff
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 18627099477
noncomputable def c1008tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6de7ad6a3a1b79c71a8e86de78d6a3a0004eb04a9c00000000602eb4800018000120192a71b798f1a8e8
noncomputable def c1008tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b6f8d47134004c71ad3500138d6b4d40006b5ac250001ad60805b758003c2500018d6b0952db8078d2d
noncomputable def c1008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1008tll c1008tlr
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4b6fad6a78c004eb0f6d74b6f8d6a78c096eb58bbf4b6e000163c0968003bbf001201bdb5c0000c87483026bad61e49b7580004830001ac10e08096ea38d5d025a3c6b5740000064382026a000de480006087483
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1295984696397) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6b5ac6b51c6878d6b58d47001e35a8e351d60801900018000), (unpackWindows 5 3 5 0x25b7025adbac0048000), c1008t⟩
theorem c1008tll_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tll.values = true := by
  decide +kernel
theorem c1008tlr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tlr.values = true := by
  decide +kernel
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1008tll c1008tlr (by decide +kernel) c1008tll_closed c1008tlr_closed
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1295984696397) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 18627115477
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cbf0cdfc0c803320ccf000c1000c3f030fc0f0f0cd
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff33f3c3fff0fffc0fc333f3c3cff0f3033ccf33f
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 18627131477
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcf0fffc3fc0cf33c3cbf033fc0fff0323c3f7f0fd0ccf00030fc0c3f03c003040332
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 18627155477
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfdfcf00c1f3f4c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff3303cfcf20ccbf32f0cfcf3
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 18627179477
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffd0fff4fffdfcff433fd3cff40ffd3c3f400c103f04333c000c3f0300fcf3f0fd
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3fffc0fff033033ccf3f203cc8f0f23ffc8f0ff
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 18627195477
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffcf0ff033cff03ffc3fcf0f2fc3f40332003040030fc0c0333c3c3f7f033
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 21196643477
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff0cffcf0ff303fc30ff00ffcfccf3333c3ccf3303c000c0303c0ccf003fc
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc8f0f2c0cc8f03200cc8c332000c800c1c0304fffc0fff33ffcffff30032
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccf3cefcf3b00f30cf3830cecc338c0cec0038c00ef033b33ce
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc33ff0c3ff30ffccfff3cf33f3cfccf3c33ccccf30f3cffcf3
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 21206243477
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c10f07c320cf0f3c00c03f030f03fc
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0f333fc3ffffc8cce33cbcf23fc8fce
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 21212643477
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8032f0c83fc00c0c3c3cf00c1
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcccef3cbff20c38fce
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 21215843477
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c1f0c8f3c00c00f030f03fc
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33fcfcef3cbff233380f3
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 21228643477
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80c1f0c83320ff0ffc00c0c3c3cf3ffc
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0f333ffcfff3f8ffef0fbf3e33fbffe
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 21238243477
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff33fbcf2ffc8ffe0cc80c1f0c8f3c00c0c3c0ff3f32
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 21244643477
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2f0c8332fcc83fc3ff0f3c00c0c3c33f00c1
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe03cc3f3f3f83fef0fbf3e33f8ffe
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 21247843477
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c1f0c8f3c00c03f030f03fc
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef3cbff233f80f3
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 22467059477
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1003430d000430100c0c3c3cf00c1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffffc80f333fff3200cbc320ccbcf2
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 22467075477
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc0f3f3cbff203fc3320f37c32030403030f0f3c0f07f32
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 22467091477
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c80c10f34c3c00c03303cf0332
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 22467099477
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff200c80c10f34f3c00c0c3c0c07c32
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22467107477
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf203cc3cdf0c8f3c00c0c3c0304332
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 22467115477
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0f333ffff2fccbcf20ccfc3203043cd30f003033c0ff03cf0332
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 22467155477
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf203cc3fdf0c8f3c00c0c3c0304332
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 22467171477
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff20ff40c10f04c3c00c03f03cf3c32
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 22467179477
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c83c10ff4f3c00c0c3c0304332
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 23759843477
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c338f3ce3cfc80ff23ffc800c100cc833fc000c0333c0fff0f0f2
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfff0ffffc3ff0cffc0ffff00ffc0ff3ff380cf303fcc03ff
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 23766243477
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bcf2ffc80f30cc80c1f0c8c3c00c03303cf3f32
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 23769443477
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83cef0c80c100c8f3c00c0c3c0c04332
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 23791843477
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fef3cbff203cfc320cc8f3c00c0c3c0307f32
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 23798243477
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83fef0c80c10f04c3c00c03f03cf0332
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 23801443477
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ffbcf2ffc80f30cc83c1f0c8f3c00c0c3c0307f32
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 25071843477
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffe033ccf0f23c3f8f3fe0fff000c1000c0333c0cff00332
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3fffc0fcf0fffc3fff3ff
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 707051497
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x307f03c0ccf0c03c000c0f030fc0c3c03c
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff0333c3cc0332cc334f0cdfc3373033
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 707059497
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33c3cff0f300ccbf0cdf00cbf033f0037000100307f03c000c3f0300ccf0f0cd
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 713467497
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33c3cff0f3f003bc03200ccbf0333c337000100307f03c000c3f0300ccf3f0cd
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 716667497
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfc0f33c3ccf03300ccbc00efc0cff0cd00304f0cdfc0f00030fc0c3303c0ccf30032
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 719867497
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3340332c033700c100334f0cdfccf0333ccccf3f030000c03030fc0f000c1
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cf0cf3fc3cc0cf3f33cf0033fc0cfc00ef0cc8000e000ccf0f3
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 726267497
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337f3cf0f0f3c0307f30f3c3c3000c0c303cc0c3c
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfcf3c33bc33fccf00e0c383323f37fcd003b30e
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 729467497
noncomputable def c1044tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1f0f0f3cfcf3cf000c3c30fcc0c3c
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334c0df0340c1f004f01fc0400d
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1044tll c1044tlr
noncomputable def c1044trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b332003b0323f37fcd00c8332
noncomputable def c1044trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cfc33f03b30ec33bf33
noncomputable def c1044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1044trl c1044trr
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tll.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tlr.values = true := by
  decide +kernel
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044trl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044trl.values = true := by
  decide +kernel
theorem c1044trr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044trr.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1044trl c1044trr (by decide +kernel) c1044trl_closed c1044trr_closed
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 735867497
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f3cfc333ccff33cc3b0ceff34332c038c33
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 742267497
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0334f0cd0033400c1c030700cdcccf3f03c0ccf33030000c03030fc0c3f33c
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf3c33cff0f3033cfccf3fc0cf003ef00fbc33200ccb0332000f8f0f3
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 745467497
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3033cfc03efc3340332fc0cf300100307f03c000c3f0300ccf0f0cd
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 751867497
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33400c10c337f03c000c0f030fc0c0333c
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff0333c3cfc03efc3340332300fb3033
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 761467497
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf337f0cd03337fcc10f304fcc13c337f0c100304f0c10ccf00030fc0c3f03cfccf00cc1
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3033ccfcf33c3cff33efc0cff0f30ccf8c33ef0cfbc03eff334033200cf8f33e
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 767867497
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f3033cff03300ccbc03e3c3cc00c13c337f03c000c3f0300ccf3f0cd
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 1987075497
noncomputable def c1051tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf0f33c30cf3c33c0ccf3f03c00cf3f030000c300303c0f3033c
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3320ccc80332c0cc8c332f0304f0cd0030700c130307f0cd
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c1051tll c1051tlr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33cc3cf3033cf0cf3333cf30f33c3cff0333cccbf3320c3cff0f3
noncomputable def c1051trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccfff33fcccf0f33f3ccf0333f0ccf3f3cffcf3f003ccccf
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1051t⟩
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tll.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlr.values = true := by
  decide +kernel
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trl.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trr.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 4547075497
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cf0f3033cff03300cc8f033f03cff0cd00304f0cdfc0f00030fc0c3303c0ccf30032
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 8387075497
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337f3cf0f0f3c0307f30f3c3c3000c0c303cc0c3c
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3f0cf003f00f0c3ff3303cc3323f37fcdf0cfcf3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 21187075497
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00c10f07cfc3cf3f3c33f0ffc
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cc3320f34fcdff37c33
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ffcffc0fff0ff33ffcff0ff
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 707091497
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0cf3fc0cff0cd00cc8f0f300304f33cfccf3f03c000c3f0300ccf0f0cd
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 707099497
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9bd6000e894000328ca254cdf1a32340000000320100014650804004b28499c4cde3a32341337800058c00000000601eb4800018000120192671337b28c8d0
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x266000de4c099d1947939bd6000120c0000c874830001421d20c004b23464d00000190e08099d191a3d4cde01d18b40998e8ca3d001346519340003284382
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73976357) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc8d28ca0074a3231a319460e8c650801900018000), (unpackWindows 5 3 5 0x1334cdf37ac0048000), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73976357) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 719907497
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33200304f0cdfc337f03c000c3f030cc0f0333c
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3303cfc0f33c3ccf033ccc38f30efcc3bf033
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
