import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def c925M : Machine 4 := unpackMachine4 24092965477
noncomputable def c925tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccfc30cf00cfc330f0c03c030f0033c333c0c0f0033c0cc30000c0c03030cc0003c
noncomputable def c925tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c2ccc0800c2cf00b30020f0083302ccfc403f10cfc43cf10c3c730f1cf3c43002
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c925tll c925tlr
noncomputable def c925trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcce0c338f0ce0033b330e3cc38c0ce3f038f00e0f03b3cc2033083cc20c038330e
noncomputable def c925trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333f00cfc333f0f0fc0c3f330ff3c3f0c0ff3333000fc03330f338fcce0cccf303f
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c925t⟩
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tll.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlr.values = true := by
  decide +kernel
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trl.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trr.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 24156965477
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0830020f0083cf10c3c40cf10cfc40c3c333c0003c30cc00030300c0cc30303c000f1
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc0c3f0f0fc003f3f33803330c0fcf0ce3cc3800ce3f038300e3c0383c0e0cc380cce
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 23196965497
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0f133c4c02c0f303100c303000f00f1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f30ff3033c0c03fc338c03303bc0e0338303
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 23836965497
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x82045a266454c0000283867d900a44e1600000029118080009820457697d91400001808000500000a0e00055139d5cc400000000c5017d91400034c64000600029f440000000000c0191460000030019f640000140400093a045769
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x260820457c019f29139d670005513a0457c019f0000192b7d914000a453c00093a08115f00000000a445c000644e74c7e00002045a240c00003a045a560095ce82081180257820820460155ca44e81d8000039d3151b
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2573841473606) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x82080e82044e81139d82044e81100a44a44e000280000), (unpackWindows 7 3 6 0x19f19f6400150002400067d9140000), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2573841473606) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 23070013237
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10cf7f31ccc4f3103c4cccf333cf000c0cf0c030331
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffcc2c308cc23038ffdfff43fd3cf7f3dcff40c2
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 23070013257
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4cccf333cf000c0c3033c0c0c
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f40f1ccc4f31fcc70f1
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c930tll c930tlr
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0e00fccc2030b0c2f30bffdcff4ffdc3f4f3dfcf40fd0ff4c02
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 23070013297
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f0308cc230380f10cf4ccc00c0cf00cc43fd
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 23070013457
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c433103c7c3c00c3c3033c0cfc
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308cc230383fd0cf4cfdf3f7c02
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 23070013497
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f0cfccce3038f0e00fc0c20cf43fd0cc403033c0cfc03c4cc2
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 23454021217
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0c0c03ffc3bc0e3c380ce330833d03080f100c033133c4c0e
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 24094021217
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc20fc433d03080f100c00f00cc4cf1
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ccc03f30fc0cef038f0efc38cce
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 23198565237
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff0380ce0c0ccf103c8c0c00c303003c4c0e
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 23262565237
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff0380ce0c0ccf103c8c0c00c303003c4c0e
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 23454565237
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f133c4ff1c3c0c0c00c3030ccc0f0c
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0c03f30fc0cef038f0efc3bcce
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 23838565237
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff0380ce0ccccf103c8c0c00c303003c4c0e
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 23902565237
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc40f2f3c40f133c4ff13c30c0cf03333000c3030c3c3f0c
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03f30fc33ff3380ce3338f0e303bc0efc38333
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 24094565237
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40f203c4cf10fc70f0303333000c303003c0f0c
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc33300fcc3f0338ccef038f0efc3bcce
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 24158565237
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f133c4ff1c3c0c0c00c3030ccc0f0c
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0ccc03f30fc0cef038f0efc3bcce
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 23070613257
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0cfc33031f03030c00c3c30303330c
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcf2303803f03cb0f23337ccd30c8cf2
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 23070621257
noncomputable def c944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30340f1c3c4f31f0c7331fcc73f1
noncomputable def c944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c944tll c944tlr
noncomputable def c944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3203cbc32ff34c323ccbccdcf370cd3c37f0d3334fcd
noncomputable def c944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f3f3803fc0fcc0e3c38ff233cbcf2ffc8cce
noncomputable def c944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c944trl c944trr
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c944t⟩
theorem c944tll_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tll.values = true := by
  decide +kernel
theorem c944tlr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tlr.values = true := by
  decide +kernel
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c944tll c944tlr (by decide +kernel) c944tll_closed c944tlr_closed
theorem c944trl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944trl.values = true := by
  decide +kernel
theorem c944trr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944trr.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c944trl c944trr (by decide +kernel) c944trl_closed c944trr_closed
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 23070637257
noncomputable def c945tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc30330c3cc30f00c000c0f0300c033f00c
noncomputable def c945tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cb30cdcc0cbc0f1f00c400f1303c430cd
noncomputable def c945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c945tll c945tlr
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0cfc033f30cfcc03fcc038003ff00fffcf2cf3c8fcf2033cb30f23c3cbf0f20f3c8300e
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c945t⟩
theorem c945tll_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tll.values = true := by
  decide +kernel
theorem c945tlr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tlr.values = true := by
  decide +kernel
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c945tll c945tlr (by decide +kernel) c945tll_closed c945tlr_closed
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 2) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 23070677257
noncomputable def c946tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310cc30f30cfcc30f00c000c0f0300c033f00c
noncomputable def c946tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cb3032003c830fd003c4c0f1f03c730fd
noncomputable def c946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c946tll c946tlr
noncomputable def c946trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300e3f3cbfcf20c0383cf23c3cbf0f2033cb3cf2
noncomputable def c946trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfc033f30cffc03fcc338003f300fcf03f
noncomputable def c946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c946trl c946trr
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c946t⟩
theorem c946tll_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tll.values = true := by
  decide +kernel
theorem c946tlr_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tlr.values = true := by
  decide +kernel
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c946tll c946tlr (by decide +kernel) c946tll_closed c946tlr_closed
theorem c946trl_closed : every (GhostNGram.checkLocal c946M c946S 2) c946trl.values = true := by
  decide +kernel
theorem c946trr_closed : every (GhostNGram.checkLocal c946M c946S 2) c946trr.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c946trl c946trr (by decide +kernel) c946trl_closed c946trr_closed
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 2) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 23070613277
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c43c0c003c73ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f0fc38003f0f03800f20c038330e30cc8c032330c8c3cd03334cccd33f34cf32
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 23070621277
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f03033100c0c303033331
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff3c8c0e00ff0f2c33703203c8cf2
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 23070669277
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0e00fccf203cb0f2f3cb0fdc3c40fdf03003030c0c0c03c7032
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 24158565297
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c380f2303bc0e03c4cf100c0c0c3c30ff1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fc3cc03f30fc333033bccec0cf333
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 23070613437
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c8c0e3c383cd3cf00f13334fcd
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 23070637437
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c3803f03c8ccd3f34c0e3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 23070677437
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4f3c03c4cfdf3c3ff000c3c30fcc0c3c
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff3f3803f3038f0e333bc3f
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 23070693437
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c8c0e33f7ffc03c7cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 23070701437
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00fcc0e0ff4ffd03c8f0e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 23070621457
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x46346153e6e000e87400031542810000000ca04000468c2810000c8d1854059d1918d00166c8c63400598e8c8a8000000006033738000180000e00232f0059c6318d0
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d18a9d200000021e5c002b2349b20000043ce08002800040e000b18d26c807c807465d000e3a31594002b231a4d01f20002e84002d191a4d000b18c6934f9b8000382
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85502493) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d191a00748c62c8c68c88e8ca31400200018000), (unpackWindows 5 3 5 0xf93e6e001c0028000), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85502493) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 23070637457
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x434e08000355138201eb6b366a407a8dcd9a901eaeb366a4f5980003823d66000dc74003d9aaac40000000ca040038008ab400000000602b338000180000ee6aab1007a80009a1
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1eaeb59b3c07adad66cf01ea01b9b3c00039aa89f000166aa27c07a8dd66cf000f6b355580038dcd556000eeb35558f59bad6b363d6601bacd8f598dd6b363d676b5acd80000008697
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb5aceb586eb006eb59aeb346e6d9aa735400200018000), (unpackWindows 4 3 5 0x1ea7acc0038000), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 23070677457
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800040e0000043ce080003d9538201f3ad3eec407cae0fbb101f30d3eec4f9b80003823e6e000e674003e9eccd40000000ca040038008cbc000000006033738000180000f07b335007c8000ba1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7ceb5a7df01f2b869f7c07cc35a7df0001a7b2a7c0000008797000107b2a7c07c81707df000fad3d998003ae0f666000f0d3d998f9beb5ad3e3e6eb86b4f8f9bc35ad3e3e6e002e13b379800058f
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072535375166) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd6b50d6970d0170d69f0d3d707e9ec83d8002c0040000), (unpackWindows 4 3 5 0x1f27cdc0038000), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072535375166) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 23070693457
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303803ff0c8cfdf3f40f2f0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 23070701457
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbc8003a9d000fc8b377000000032810000f5d4a04003bd72dc4000000006037938000180000e0023710003ca2cddc
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11138201f601d5f940038eaf5ed3ef20000e0807df391cb101f6000328407dbe51cb101f72e472c407dd5ebcc9
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90094237) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3be5166e3ef32e73918fbcf39ce46000b57ae558fbcd5f2e460001165ce08002800040e3ef23abe4b8fbcbe5ce46
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7df39c8e701f757ca39c07dbe5c8e701f72e7239c0004a2cb9f000fce459b800000088970000f5ca25c000722cb9f
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018762862) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48567170) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe7392e71f2e0075abe4f5cb9c8cb917ca23abf9164a2cabd600200018000), (unpackWindows 4 3 5 0x1f67de40038000), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90094237) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018762862) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48567170) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 23070717457
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x434e08000355138201eb6b366a407a8ded9a901eafb366a4f5980003823d66000de74003d9aaac40000000ca040038008ab400000000602b338000180000ef6aab1007a80009a1
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1eafb59b3c07adad66cf01ea01bdb3c0003daa89f000166aa27c07a8df66cf000f6b355580038ded556000efb35558f59bed6b363d6601becd8f598df6b363d676b5acd80000008697
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb5acfb586fb006fb59afb346f6d9aa7b5400200018000), (unpackWindows 4 3 5 0x1ea7acc0038000), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 23070613477
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf230380f2f337c3233c80f13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 23070621477
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1030343c3c000c40c313ffc3fff0ff3c0f3f0fcfc0303c
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcd3ff34fccd0cf34f3cd0c334f0cd0cc340f0d0fc343ccd
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e000fcff32003c8300e0ccc8f3323c0c83c323f0c83f32
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 23070629477
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c334303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc330e0c0383c0e0fc38f3323fcc8f0323cf34ffcd3f0c800f2
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 23070669477
noncomputable def c965tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aa6abcc3deaa9aaf30003a1eabcc3dea87aaf32b7aa1eabcc000e0022ed0f7a8008bbc00000000600f7a8000180adea0000602b7a8008bbc
noncomputable def c965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b8000aa2bd6e0002a88002800040e3de2000103ab78800040e00000434e080003d533820000000ca0407b80038d5bd6e000e3540004d53382
noncomputable def c965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987865320396) c965tll c965tlr
noncomputable def c965trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf7abd5355eadeaf54d578f7a810f55eadea043d578003bd5355e01ef354eaaaf5bcd53aaabd6e043eaa807bbd53aaabd6ef54eaa8003810f55e
noncomputable def c965trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7baa6a9d7bd6ea9aa75ef5b80087c701ee87aa75ef5ba1ea9d7000087aa67c0002a6a99f3deb354d57ab7acd5355e00000021a5c07b80087c7
noncomputable def c965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020605790) c965trl c965trr
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33152891562) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1354dea9810f54d487a80040000), (unpackWindows 6 3 5 0x2f5b80f7adea7bd40038000), c965t⟩
theorem c965tll_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tll.values = true := by
  decide +kernel
theorem c965tlr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tlr.values = true := by
  decide +kernel
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987865320396) c965tll c965tlr (by decide +kernel) c965tll_closed c965tlr_closed
theorem c965trl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965trl.values = true := by
  decide +kernel
theorem c965trr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965trr.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020605790) c965trl c965trr (by decide +kernel) c965trl_closed c965trr_closed
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33152891562) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 23582565497
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303bc0303c403030f00f2
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 24094565497
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33380f23038f0e33f0ffc00c0c3c3cf00f1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcffffcc03ff0cff33f3cfc3f
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 23198565577
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0c0c0f200c0c3c03c4c0e
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 23262565577
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0c0c0f200c0c3c03c4c0e
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 23838565577
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffc0e033833333c40f200c0c3c03c4c0e
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 23902565577
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f0338c0e3c38cce03cbf3c03c7c3c00c0c3c3cf0cf2
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 23134733217
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340f20fc4ff130370f003c733000c303003c0cf1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc30300fcc3f0338ccef038f0efc3bcce
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 23198733217
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff0380ce0c0cc0d03c80f100c303033c4c0e
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 23262733217
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff0380ce0c0cc0d03c80f100c303033c4c0e
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 23326733217
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc303f0380ce030cc0d03c80f100c303033c4c0e
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 23454733217
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ff13034f0dc3c00f100c3030ccc0cf1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0c03f30fc0cef038f0efc3bcce
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 23518733217
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c7f3103c70f000c3030ccc0031
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbf0d30cbc0d3fc7ff13034f0d
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f0efc38c0efcc80f2f3cbc0e
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff33830300ffc3f
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 23582733217
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc70f000c3030ccc0c31
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8f0dfc34c0df3c4ff1ffc7c0d
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f0efc38c0efcc80f2f3cbc0e
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff33830300ffc3f
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 23646733217
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ff13034f0dc3c00f100c3030ccc0cf1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30300fcc3f033bccef038f0efc38003
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 23838733217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff0380ce0cccc0d03c80f100c303033c4c0e
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 23902733217
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340f2f037ff13034f0df3c40f133c733000c3030c3c0ff1
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03f30fc33ff3380ce3338f0e303bc0efc38333
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 23966733217
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0e3034f0d03c80f133c733000c3030c3c0ff1
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc33333ccccefc380cef33803f
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 24094733217
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340f20fc4ff130370f003c733000c303003c0cf1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc33300fcc3f0338ccef038f0efc3bcce
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 24158733217
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ff13034f0dc3c00f100c3030ccc0cf1
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0ccc03f30fc0cef038f0efc3bcce
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 24222733217
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ff13034f0dc3c00f100c3030ccc0cf1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0ccc03f30fc0cef038f0efc3bcce
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 24286733217
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8c0e3fc4c0d3c373f003c733000c3030c3c0cf1
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0f30fcc03ff33bfce3c3bf0e0338333
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 23134757217
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcc0e33cbcf2c00fc0d03cb0f100c00f130370f2
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 23454757217
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c8c0ec00cc0d00c0c3003c40cd
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 24094757217
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff34ccdf3343cd03c4c0d00c0cf0f3c3c0d
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03f3fcbff233cbcf20fc8c0e
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 23070813237
noncomputable def c990tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7cd0002b51268d0151cd09bfb1a5f2a26fede97ca83cd0002b51007e8000ca89bfa00032a1f34000018000000000600f3400001809a3400032a26fe8151ca8
noncomputable def c990tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26f9800046401e60545190f3452f4d5c7cd14bd3570079800046401fb7a5f340f342a34d5c9a351a5f34007ec697cd09a357a5f341f342a34d5c
noncomputable def c990tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33958468816) c990tlll c990tllr
noncomputable def c990tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f37800aec53cdea8abb166f980036a1000e002bb14f37800aec59be77a5d190000000328101e71a5d1926f9c69746401e77a5d19007980036a1
noncomputable def c990tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f3452f96e9000e00667d4f342a396e97cd0a8e5ba4f3452f96e9000f4bd3b74f3400196e93cdf4babb15f37d2eaec5000ea8d3b75f3400196e9
noncomputable def c990tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145246162629) c990tlrl c990tlrr
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678316143716) c990tll c990tlr
noncomputable def c990trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5e97382000a0001439f37d2f99f500000544e0800046973827cdea8e67d4003d2f99f57cde00667d4003aa399f53cdea8e67d4f37d2f99f5
noncomputable def c990trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f378151a4e000f1a5e93a6f9dd517a2000e0546938f378151a4e01e71545e8a6f9c5517a27cda000143807981517a29be60545e88079dd517a2
noncomputable def c990trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045421884686) c990trll c990trlr
noncomputable def c990trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a34b9f00014bd2e7e686c6975669a1b7a5d598000000a8977cdf7a5e93a68680005667cdf1a5e938003de97a4e3cdf7a5e93a6868151566
noncomputable def c990trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79d2f4bbf9be74bd2efdf3452ea8b701e6a8d2efe6f9aa34bbf3cd0a8aa2ddf342a2a8b77cd0002a2dc079800a8b79be6002a2dcf3452ea8b7
noncomputable def c990trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044750837943) c990trrl c990trrr
noncomputable def c990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045764340302) c990trl c990trr
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045690423797) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e978d2f4bd151a0151a5d4a8a80050000), (unpackWindows 8 3 5 0x9be603cdf379e6f7cd079a00038000), c990t⟩
theorem c990tlll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlll.values = true := by
  decide +kernel
theorem c990tllr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tllr.values = true := by
  decide +kernel
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33958468816) c990tlll c990tllr (by decide +kernel) c990tlll_closed c990tllr_closed
theorem c990tlrl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlrl.values = true := by
  decide +kernel
theorem c990tlrr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlrr.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145246162629) c990tlrl c990tlrr (by decide +kernel) c990tlrl_closed c990tlrr_closed
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678316143716) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990trll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trll.values = true := by
  decide +kernel
theorem c990trlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trlr.values = true := by
  decide +kernel
theorem c990trl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045421884686) c990trll c990trlr (by decide +kernel) c990trll_closed c990trlr_closed
theorem c990trrl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trrl.values = true := by
  decide +kernel
theorem c990trrr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trrr.values = true := by
  decide +kernel
theorem c990trr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044750837943) c990trrl c990trrr (by decide +kernel) c990trrl_closed c990trrr_closed
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045764340302) c990trl c990trr (by decide +kernel) c990trl_closed c990trr_closed
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045690423797) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 23070813337
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00fcc3d33f40f23033c0c00c3c3000300f1
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 23070813377
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f40f230380f100c3c30f030c3d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 23070813537
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c38cce3f38ffd03c8f3d0fc4c3d33f4c0e
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 23070813577
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccce3f3803f03c8c0e3cf4cfd3ff4f0e
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 23774837217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf20c03803fd0c0f4f0fd03ff433f00ffc030f0000c3f0300f3c000f1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc30fffc0fc333f0f3fc033303ccc0fce0333803ce3c0cc003f
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 23070853357
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c43f130f4ccc00c00f00330331
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c38cce00fccf23cf7f3d03c8c0e
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 23070853437
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f23038cfdfff00f130f7cfd
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 23199045217
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30300fcc0e00c00f103c80ce
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 23775061217
noncomputable def c999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1000c70031003c730f0000c3f0300c3c3f0f0
noncomputable def c999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f34f0cd00f3700cdc0037c00d00337c0cd
noncomputable def c999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c999tll c999tlr
noncomputable def c999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ce0c03800cec033b00f23cf343032003cbc0f2
noncomputable def c999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ff003f0c0fcf33300ccf0333f0ccc003f
noncomputable def c999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c999trl c999trr
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fcc00), c999t⟩
theorem c999tll_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tll.values = true := by
  decide +kernel
theorem c999tlr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tlr.values = true := by
  decide +kernel
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c999tll c999tlr (by decide +kernel) c999tll_closed c999tlr_closed
theorem c999trl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trl.values = true := by
  decide +kernel
theorem c999trr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trr.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c999trl c999trr (by decide +kernel) c999trl_closed c999trr_closed
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 23775101217
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c380f233c8ff20cc40f100c0cf03fc03cd
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3f00fcc3f3338fce0ccfc3f
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 23775141217
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3033c00f1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc33300fc0cef0c80f2303bc33
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 23839045217
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0ce0ccc03f03c8c0e00c00f133c7c0e
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 23775845237
noncomputable def c1003tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd522054e8f354d0000ba84d22054e8f23488153a3c001397e687134d0000ba8000000006000048153a1c001337e687234d0000ba8
noncomputable def c1003tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d2397e68f234d4df9a3cd53537e68f1348e5f9a3c8d2337e68f3548cdf9a3c8d34054e8f354d0153a3c4d2337e68f134d4df9a3c
noncomputable def c1003tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326340979260) c1003tlll c1003tllr
noncomputable def c1003tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x268fcbf59009a2a6fd64a468a9bf5929aa2a6fd640268002b53291a000ad4c4d3597e68f234d65f9a3cd53597e68f29aa000ad4c
noncomputable def c1003tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12054df480004df9382000197e4e08002800050ea468005dba69aa00176e9a6a8fcbf59000000032810268005dba40000153382
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824544124260) c1003tlrl c1003tlrr
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3661700766268) c1003tll c1003tlr
noncomputable def c1003trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d3537e5f49348cdf97d28d2337e5f4b548cdf97d28d34054df4b54d01537d28d22054df4b54881537d24d34054df48004cdf97d2
noncomputable def c1003trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d1a000157a34d65f97d2d53597e5f49346800055e8d2397e5f4b548e5f97d2d53537e5f48004e5f97d24d2397e5f4934d65f97d2
noncomputable def c1003trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425932978130) c1003trll c1003trlr
noncomputable def c1003trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa468a9bf31e91a000a9b7a6a8002a6dc09a2a6fcc70000a9bf29c0003f2fca70000a99d20c0003f274830000002a65c09a000a9b7
noncomputable def c1003trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29aa3f2f8eba6a8a9be3ac09a3f2f8eba468fcbe3ac09a2a6f8eb0268fcbf31e91a3f2fcc7a6a8fcbf31e91a2a6f8eb
noncomputable def c1003trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2863177071815) c1003trrl c1003trrr
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3661056968030) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325133019090) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197e66fc81537e5ea9bc0050000), (unpackWindows 11 3 5 0x1aa6a34d269aa6a948d009a6a918d229a440048000), c1003t⟩
theorem c1003tlll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlll.values = true := by
  decide +kernel
theorem c1003tllr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tllr.values = true := by
  decide +kernel
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326340979260) c1003tlll c1003tllr (by decide +kernel) c1003tlll_closed c1003tllr_closed
theorem c1003tlrl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlrl.values = true := by
  decide +kernel
theorem c1003tlrr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlrr.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824544124260) c1003tlrl c1003tlrr (by decide +kernel) c1003tlrl_closed c1003tlrr_closed
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3661700766268) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trll.values = true := by
  decide +kernel
theorem c1003trlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trlr.values = true := by
  decide +kernel
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425932978130) c1003trll c1003trlr (by decide +kernel) c1003trll_closed c1003trlr_closed
theorem c1003trrl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trrl.values = true := by
  decide +kernel
theorem c1003trrr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trrr.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2863177071815) c1003trrl c1003trrr (by decide +kernel) c1003trrl_closed c1003trrr_closed
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3661056968030) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325133019090) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 23775845297
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fcc0e0fcf03f0fc80f233c8fcc00c0ccc03c4ff2
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 23775845497
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfff3f0fcc03ff0fcc0e3c380f100c0cfc03c8cce
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 24413445257
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30f003030ccc330080f1c3c700c00c000c00c4c0e
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 24415685257
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc833103c43f1003030c00c00f00fc0031
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcfce0c0c0c30338cce3fc8c0e3c383ce
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 24413445457
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff30c03fc30f003030ccc3f0080f1c3c703c00c003c30c4c0e
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 24414085457
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e030c0f100c003c30c7c02
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 24476981217
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f030cc0ef0383c30334cf1003403100c303003c4c02
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 24479389217
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332003430d00c80f100c00f00fc03f1
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fccce0fc8c0e3c38fce
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 24476997217
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f30fc0c3f0380030f0cc0200340cd03c4030c0c003133c4c0e
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 24478621217
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c7cf000c3c30fcc3ff0
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e030cf323334fcd30c8c0e
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 24477037217
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300800d03340f100c303000c4cf1
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f30fc0c3f0380030c0c3c3
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 24476893577
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc0e033830303c403d00c0c3030f00fd
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 24477061217
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffdf3f43fd03f4c3df0f4cfdf3c40f133c4c3100c3030f0c403d
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3c300ffc0ef008c0e030fc3f
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 24477069217
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc0e030c03f300803d03f40f100c303033c4c0e
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 24478669217
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc0e030c03f30c80fd33f40f100c3c3000f4c0e
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 24477077217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008c0ec0f40fdc3f70f133c703100c303003c403d
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00ff03f30fc3c3cf0f0c3300c0c3330cfc3
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 24478677217
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0330c8c0e0ff70fd33f73fdc0f70f100f703100c3c3003c40fd
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ffc3ffc3f03fccffc0fcfc300fc3c3c30ccc3cf0cc3f
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 24542613217
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3fc00f10334f3000c0c300cc0cf0
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003030c30e0cc800e3038f0e
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 24542693217
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00c80f10fc40fd33c03f000c0c303cc0ff0
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc003030c03f3c38cce0038c0e0c38fce
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 24542701217
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83f103f43fd33c0ff000c0c303cc00f1
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc003030c03f3c38cce0038c0e0c38fce
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 24796965277
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc400f10ccc733313ccc7033130cc7c00c000c0c00c00cc7c331
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fc030cc0c3f030ff0c20c03b30c2c000830c23c30800c3
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 24796965357
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc2f3c7c0203c4f31fcc4cf1f0c73cc30c700c00c3030c330331
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0c30f0cc0e3f0bfc2f038c3f
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 24796965377
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc4c0203c73cc0cc4cf1cc333f0c03333000c3030c3c30cc
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff00fc0c30f0cc3ff338f0efc38c0e3308fc2f03bfce
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 24796965557
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f080f133c4ff1c3f33fc00c303cccf0331
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3c300fcc3ff33bfcef038f0efc380c3
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 24796965577
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e030c0f100c303c0cc4cc2
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 24797133217
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c200c34c30d30fc4c0f100fc4c00d00cc40cf0c33c000f0000c30030c03c000f1
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f000fc0cc30f30cc03f0030c3ccecf33830ce0c03b300ecc33830c3
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 24797173217
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fcc0e0334cc23c380f1c03433000c0c300cc730d
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part174
