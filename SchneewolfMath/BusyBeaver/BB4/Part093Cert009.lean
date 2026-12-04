import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c922M : Machine 4 := unpackMachine4 23054712677
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cbf0323c3cbf0fd0c3f4f0fd0c0cbf3fc0cff0f3fc000f000303c0c3f030fc0f000c1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffcc3fff00fc03fff0ffcffce03f383fce3c3383ff23ffcbfff2fc33bffce
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 23061112677
noncomputable def c923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00c133f7cfc3cf3f3c33f0ffc
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c923tll c923tlr
noncomputable def c923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233cbcf20fc8f32fff4c32f0cbf32
noncomputable def c923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff383ff3ffc3cef03bf0ef338fce
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tll.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlr.values = true := by
  decide +kernel
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trl.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trr.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 23064312677
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f43c3d0ccf43f3d0fff000c10c3f03cfc0cff0303d
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03803f203fc8f00e0f0c833320cff43ffd0c0c83f32
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003fc0cff00ffcf3ce3fc38f0ce3f338ffce
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 23077112677
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00c1f0f0cfc00c3c3000f3cfc
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef0c83f2f0f8ffe
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 23080312677
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff003c00c3030f0c303c
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7cc103070c13307c3d
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c926tll c926tlr
noncomputable def c926trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffbc3ef3f8ff230c83f2cfcbff2
noncomputable def c926trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3ffbffe33fc3ff
noncomputable def c926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c926trl c926trr
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926trl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926trl.values = true := by
  decide +kernel
theorem c926trr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926trr.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c926trl c926trr (by decide +kernel) c926trl_closed c926trr_closed
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 23083512677
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3233f0ffc00c3c3000f00c1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0f8cfef3f8ffe
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 23086712677
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f00ffc303203fc8f0fe0cff000c1000c0f030000f030fd
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 23093112677
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e30c83f2f3f8ffc030403c00c3c3033f0cfd
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 23096312677
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83fff0f8c320fcbcfe33f4ffc030403c00c3c3033f0ffd
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 23099512677
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffefffbcfef0f8cfe0ff8c320304cfd33f0030f0c003c3ff03f2
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 24833912677
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3ff0ff4c320cc803c0304cf000c3c303fc0cfd
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 450288677
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc03030403000f0c0d
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 469504677
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c800e030403000f0c0d
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 479104677
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c800e000c0c100c003c0004c0d
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 501504677
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00cc0d30c803e03f00c100c00f000f03c1
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 504704677
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c803e030403000f0c0d
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 8130312677
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30cbc03030403000f0c0d
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 10690312677
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c00f30c8003300c00d303400100c003c0304032
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 22210312677
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30cbc03030403000f0c0d
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 453568677
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef00cc3dc304cc130c80fcc3f003c00c3030c0f00c1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 456768677
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00f0c130f4c32c3f300100c003c03f00c1
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 459968677
noncomputable def c943tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff000f0cf000c00f0c3c03f0
noncomputable def c943tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f070c10ff33fc03043c1
noncomputable def c943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c943tll c943tlr
noncomputable def c943trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc038c32003803230f43fdcff7032
noncomputable def c943trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfce300c3ce033b0ce333b3ce
noncomputable def c943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c943trl c943trr
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c943t⟩
theorem c943tll_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tll.values = true := by
  decide +kernel
theorem c943tlr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tlr.values = true := by
  decide +kernel
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c943tll c943tlr (by decide +kernel) c943tll_closed c943tlr_closed
theorem c943trl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943trl.values = true := by
  decide +kernel
theorem c943trr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943trr.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c943trl c943trr (by decide +kernel) c943trl_closed c943trr_closed
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 463168677
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03303b00330f70c13304c3230040fcc3f003c00c3030c0f00c1
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 469568677
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230380c100c003c03f0c3d
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 472768677
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00c03d30f4c3203f00c100c00f000f03c1
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 475968677
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03003803230c8c0e00f40c10f0403c00c00f003f0c3d
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 485568677
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c3c3000f0cfc
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3e33fbcfe30cbc32f0f4cfdf3f4c3e
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 488768677
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c01c3f0cfcf3f303c00c303000f00fc
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c8c3ef0f8c3dc304cc1f307c3d
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 491968677
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fc32f0f4c3230fbcfc03040fc00c003c33f0c3d
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 495168677
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80c100c003c03f0c3d
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 501568677
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80c100c003c03f0c3d
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 504768677
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffe30c80fd0ff4c3e0f043fc030403c00c03f003f0c3d
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 453576677
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f00c1c30703c00c303000f00fc
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230380fdcf04fc130f70fd
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 456776677
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3230380fd3f04c3dc3f43c103070c1c3f003000f00fcc0073c1
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 459976677
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c103f30fc00c003cc0f00c1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc323038c0303f70fd00f703d30f7032
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 463176677
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1c0f00fc00c303000f30fc
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c8c0ec00c0fdcf04fc130f70fd
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 469576677
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c0e03043c100c003c03f0c3d
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 472776677
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00cc3d03f4c3203043c100c003c03f003d
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 475976677
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03003803230c8c0e30f43c100f40fc00c003c03040fd
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 485576677
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f43c1fff00c130f40fcf3f003c00c3c30f0f03fc
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00fcfef0f8cfe3ff8c32f0c8ffdf3f43fdfff4c3e
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 488776677
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f043c1cf04cc103070c1f3073fcc3f03fcc0f0030c0c003c03f3c01
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffe30c8ffdfff4c3e0ff4cfdf3f40fd30f7c3dc3f73fd
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 491976677
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fd0ff00c100c003c03f03c1
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00ccfef3f8ffef0c8c3e3ff7ffd30cbc3e
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 495176677
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c3e03043c100c003c03f0c3d
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 501576677
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c3e03043c100c003c03f0c3d
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 504776677
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c3e03043c100c003c03f0c3d
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 453584677
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce030403000f0c3d
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 485584677
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fe30cbc3233f80c130f4c3c00c003cf0f3c3d
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 488784677
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80fe030403000f0c3d
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 491984677
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fe30fbc3e33fbc3d30c80c100c003c30f7c32
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 501584677
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc0303f8c3230f8cfe0f043fc030403c00c03f003f0c3d
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1730392677
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cbc03030403000f0c3d
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 5570392677
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c003f00c00f0304c3d00c003c0004c32
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 8130392677
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf4c3dfcf00c1f0f7c3c0cf003c00c033030f0f3c
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff30fc0f033fcf2f00ff32f0c8f3233cbf03
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 11970392677
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c3d3cf4c320cf000100c033000f00c1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ff03ff0ffc0fcc3000fc030c0c00f
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 14530392677
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0330cbc3203fc0c130f4c3c00c003cf0f3c3d
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 15810392677
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30cbc03030403000f0c3d
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 18370392677
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c003c0304c32
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 533440677
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303bc03030403000f0c32
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 536688677
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c0e030403000f000d
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 536712677
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc030038c0e000c00d00c800100c003c0304c32
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 536768677
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03d30c8c0e03f00c100c00f000f03c1
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 536776677
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c0e030403000f003d
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 8223040677
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303bc03030403000f0c32
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 9503040677
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ef00c0c100c003c0004c32
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 21023040677
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32303bc0303f00c100c00f000f03c1
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 22303040677
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303bc03030403000f0c32
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 549568677
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff3c3c00c3c3000f03fc
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3f8c3ef3f4c32f0cbc3e
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 549576677
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f040fcf3f003c00c3c30f0f03fc
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00ccfef3f8ffef0c8c3e3ff7ffd30cbc3e
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 549584677
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033ffbffef0f8c3230f83fe33f7cfc030403c00c3c3033f3cfd
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 565440677
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c3e03f003000f00c1
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 568696677
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00c3c10334c3203f030100c00f000f00c1
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 568712677
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc83032030c83c320030400cd000c0003c030f00ccd
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30c33033cc0cf0c33c00cfc03030f83c3e0ccf80303
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 568768677
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc0330f83fd30c8cfe0f043fc030403c00c03f003f00fd
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 568776677
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f4c3230f80c100c003c03f03c1
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 14651840677
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c32f0c83f2f3f3ffc00c003cf0f00c1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc0333fc3fe03f8cfef3f8ffe
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 8255040677
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c32fcf00c1f0cbc3c0cf003c00c033030f0f3c
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff30fc0f033ff3ef00fc3ef3c8c3e3cfbf03
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 9535040677
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03033c3c130c8c3e03f030100c00f000f00c1
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 14655040677
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0330fbc3e03fc0c130c8c3c00c003cf0f3c32
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 21055040677
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33fbc030f043fc030403c00c03f003f0c32
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 22335040677
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3ef00c0c100c003c03f03c1
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 8258240677
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc0f030403000f0c32
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 9538288677
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30cbc03030403000f000d
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 9538304677
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc32300fc03030400d00c003c0004032
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 9538376677
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30cbc03030403000f003d
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 9538384677
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00c03d00c003c0304c32
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 9538392677
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30320f0c8333200304003d000c0003c030f00c3d
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3c30c300f0f03cf3030300cfc0300c0c00c3
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 10837440677
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003bc03030403000f0c32
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 10840640677
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00ef00c0c100c003c0004c32
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 10869440677
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303cc3200f8c3e03f00c100c00f000f03c1
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 10872640677
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00fbc03030403000f0c32
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 14658288677
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33cbccd30cbcf20304f3cfcf003c00c3c300cf0ccd
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 14658296677
noncomputable def c1013tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1756bbd89b86af60003a817568fd89b800203f626e1756800058c000000006017568000180000800016308bd8000ea0
noncomputable def c1013tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1756cfbe9b800203efa6e1756bbbe9b80020eefa6e000803be9b85d5b3f626e00084fd89b85d5a0efa6e17568fbe9b8
noncomputable def c1013tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2210236856) c1013tllll c1013tlllr
noncomputable def c1013tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17568fbe5cc00213f6173175683be5cc00200ef97300083bd85cc5d5a3f617300080fd85cc5d5aef61731756cfd85cc
noncomputable def c1013tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1abdf7ceed882f6000fb61abdfb0eed882f7ec3bb600084fbe5cc5d5aeef97300083bbe5cc5d5b3ef9731abd8003ed8
noncomputable def c1013tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163992012) c1013tllrl c1013tllrr
noncomputable def c1013tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2231101880) c1013tlll c1013tllr
noncomputable def c1013tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1756bbd872d0001df3a0457568fd872d00203f61cb60bdf7d3ed86af7ec4fb620bdfb13ed86af7df4fb600000003201
noncomputable def c1013tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1756cfbe72d00203ef9cb5756bbbe72d0020eef9cb575683be72d5d5b3f61cb40084fd872d00080ef9cb57568fbe72d
noncomputable def c1013tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2210236205) c1013tlrll c1013tlrlr
noncomputable def c1013tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1abaf7d3f3582ebdf3bcd5abafb13f3582ebec4fcd60bafb0ef356aea000fcd60ba8003f356aebec3bcd5abaf7cef35
noncomputable def c1013tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x417877b154105807ec55ab57877b15400077d38410001ec3a10400077ce8410001ec4e106ad5807ec55
noncomputable def c1013tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249212116789) c1013tlrrl c1013tlrrr
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2231101229) c1013tlrl c1013tlrr
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2250017402584) c1013tll c1013tlr
noncomputable def c1013trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x105807df6d01160077db6ad5801df6dab5601f7db6ad5fa7ec550417e77b156ad5e27ec55041789fb154105fa7ec55
noncomputable def c1013trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ad58000382ab57e9f7db4105fa7df6d01160000e0aad5e27df6d04178777db6ad5f9ddf6d0417e777db4105e27df6d
noncomputable def c1013trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943631613805) c1013trlll c1013trllr
noncomputable def c1013trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x105fa7eae2ab5789fab88105e27eae2ab57e9fab8aad5f9deae2041601fab8aad5e1deae20417877ab88105f9deae2
noncomputable def c1013trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab5789f6beaad5f9ddafa0417e776beaad5e1ddafa04160076beaad5807dafa041601f6be8105e1ddafa
noncomputable def c1013trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943529114362) c1013trlrl c1013trlrr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943529511650) c1013trll c1013trlr
noncomputable def c1013trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ad5e1d6dd7ab56002367ead58076dd7041601db75dab38000403ab57e9f6be8105fa7dafa22ce000100c0458008d9f
noncomputable def c1013trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aba80036f70417e9db75daba80006f782ea0001bdc105e276dd7ab57e75b75c105f9d6dd7ab5789db75ead5fa76dd7
noncomputable def c1013trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70298463703) c1013trrll c1013trrlr
noncomputable def c1013trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aba8003b7b82ebec4dbddabaf7d36f782ebdf4dbde0baf7ce6f76aebec39bde0bafb0e6f76aebdf39bddabafb136f7
noncomputable def c1013trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82ebdf4edee0bafb13b7b6aebdf4edee0baf7ceb7b6aebec3adee0bafb0eb7b6aebdf3adedabafb13b7b
noncomputable def c1013trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249086483323) c1013trrrl c1013trrrr
noncomputable def c1013trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249086482167) c1013trrl c1013trrr
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70299147002) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943656782933) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0x9f7ceef87df03bef4fd89fbcef61de00fde9f713ef9ddc3ba01f400ecfd877b03f63be9fb13ef9dec380018000), (unpackWindows 9 3 5 0x41756aea0041756820bab56022c0020000), c1013t⟩
theorem c1013tllll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tllll.values = true := by
  decide +kernel
theorem c1013tlllr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlllr.values = true := by
  decide +kernel
theorem c1013tlll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2210236856) c1013tllll c1013tlllr (by decide +kernel) c1013tllll_closed c1013tlllr_closed
theorem c1013tllrl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tllrl.values = true := by
  decide +kernel
theorem c1013tllrr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tllrr.values = true := by
  decide +kernel
theorem c1013tllr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163992012) c1013tllrl c1013tllrr (by decide +kernel) c1013tllrl_closed c1013tllrr_closed
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2231101880) c1013tlll c1013tllr (by decide +kernel) c1013tlll_closed c1013tllr_closed
theorem c1013tlrll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlrll.values = true := by
  decide +kernel
theorem c1013tlrlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlrlr.values = true := by
  decide +kernel
theorem c1013tlrl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2210236205) c1013tlrll c1013tlrlr (by decide +kernel) c1013tlrll_closed c1013tlrlr_closed
theorem c1013tlrrl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlrrl.values = true := by
  decide +kernel
theorem c1013tlrrr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlrrr.values = true := by
  decide +kernel
theorem c1013tlrr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249212116789) c1013tlrrl c1013tlrrr (by decide +kernel) c1013tlrrl_closed c1013tlrrr_closed
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2231101229) c1013tlrl c1013tlrr (by decide +kernel) c1013tlrl_closed c1013tlrr_closed
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2250017402584) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trlll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trlll.values = true := by
  decide +kernel
theorem c1013trllr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trllr.values = true := by
  decide +kernel
theorem c1013trll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943631613805) c1013trlll c1013trllr (by decide +kernel) c1013trlll_closed c1013trllr_closed
theorem c1013trlrl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trlrl.values = true := by
  decide +kernel
theorem c1013trlrr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trlrr.values = true := by
  decide +kernel
theorem c1013trlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943529114362) c1013trlrl c1013trlrr (by decide +kernel) c1013trlrl_closed c1013trlrr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943529511650) c1013trll c1013trlr (by decide +kernel) c1013trll_closed c1013trlr_closed
theorem c1013trrll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trrll.values = true := by
  decide +kernel
theorem c1013trrlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trrlr.values = true := by
  decide +kernel
theorem c1013trrl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70298463703) c1013trrll c1013trrlr (by decide +kernel) c1013trrll_closed c1013trrlr_closed
theorem c1013trrrl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trrrl.values = true := by
  decide +kernel
theorem c1013trrrr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trrrr.values = true := by
  decide +kernel
theorem c1013trrr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249086483323) c1013trrrl c1013trrrr (by decide +kernel) c1013trrrl_closed c1013trrrr_closed
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249086482167) c1013trrl c1013trrr (by decide +kernel) c1013trrl_closed c1013trrr_closed
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70299147002) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943656782933) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 21061440677
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330fcc32c304cc130380fcc3f003c00c3030c0f00c1
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 21064640677
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330ff0c130c8c0ec3f300100c003c03f00c1
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 21071040677
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc03303b003f00c0c10f0403c00c00f003f0c32
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 21077440677
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0ef00c0c100c003c03f0c32
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 21083840677
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300c00e303bc0300c80c10f0403c00c00f003f0c32
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 21087040677
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fcc32303bc0303f00c100c00f000f03c1
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 21096640677
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c01c3f0cfcf3f303c00c303000f00fc
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0fbc0330fcc32c304cc1f304c3e
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 21099840677
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc3ef0c8c3ef00fcfc03040fc00c003c33f0c32
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 21103040677
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0c100c003c03f0c32
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 21109440677
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0c100c003c03f0c32
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 21115840677
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fcffe33f83fef00cc3e30c83f20ff003000f00fc03040fe
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 21119040677
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fc0ff3ff8c3e33fbc030f043fc030403c00c03f003f0c32
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22338288677
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cd333433c00c033000f00c1
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc333cbc03fc0cc3f
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 22338312677
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23334c323cc80c100c003c0cf00cd
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcc3f00c303fc0cc3f
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 22338384677
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f2f00cc3f03f43fd00c003c0304c32
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 22338392677
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30320f0c83f320030400fd000c0003c030f00cfd
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3cf0c303f0f0fcff030300cfc0303c0c03c3
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 23637440677
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc833c00c033000f00c1
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc3333bc03fc0cc3f
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 23669440677
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f33f8c3e03f8ffe0f043fc030403c00c03f003f0c32
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 757464677
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c133343fc00f00fc03043f03fc0cf000c3c30f3c3ff0
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0cc3fec3f8cfecffb03e30fbfcd0f34fcd30c80fe
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 1986288677
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30733c3cf3f3c00f303c00c3030f0c033c
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0cfccd3307cc13334c32
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 3266288677
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004f3cfcf033c00c3c3000f333c
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0ccc32c304ccdf334cf2
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 4546288677
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13cf3f3c030433c00c3c3000f333c
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cccf2f33703230cbcf2
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 5826288677
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3303c00cf3c33c3ccc3f330000c33030fc0c0003c
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccdfc3343ccdcf337c0cd3ccf3f33c00304f0cd
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1036tll c1036tlr
noncomputable def c1036trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf2fc3c83cf2cf3cb30f20c0c8f0320c3c8f0f2
noncomputable def c1036trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f3c03ff00f3cc3fc0f3f00ccf033fc0cfccf3
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trl.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036trr.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 8386288677
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00c3c3000f3c3c
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cfc323337ccd30c8cf2
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 9666288677
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10cf0f3cfcf0c3c00c3c3000f3c3c
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0ccc32f034ccdf337c32
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 12226288677
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334333c003040cc100cc0003c000c03030fc0c0033c
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0003c300f3c03c00330c0c830f23c3c8f033
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 14786288677
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccd30cbcf20304f3cfcf003c00c3c300cf0ccd
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 16066288677
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00733c3cf3f3c00f303c00c3030f0c033c
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f3cbc333337ccdc304cc1f304c32
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 17346288677
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0cbccd30c8cf20304f3cfcf003c00c3c300cf0ccd
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 18626288677
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccd30cbcf20304f3cfcf003c00c3c300cf0ccd
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 22466288677
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccd30cbcf20304f3cfcf003c00c3c300cf0ccd
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 706296677
noncomputable def c1045tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x173a8f165c4001ccc5971173ac7168b05ceacc5a2c000747168b0001c3c597100070f168b05cea3c5a2c0002000058c0000000060167480001805cea000163000733168b0
noncomputable def c1045tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x173ab31662d001d1c598b573a8f1662daace000f0940020f1662d001ccc598b40458078b1d9d5601e2c740000003201001d1c5971173ac7165c400018b31c448b38003c25
noncomputable def c1045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596305008068) c1045tll c1045tlr
noncomputable def c1045trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27558000382039601e276aab9e2d1c55aae78b33155cb9e2d1c5501160000e080e5da38b4d9d5768e2d340e5d998b4d00018b31ce400062d17399d576662d35cb9e2ccc55
noncomputable def c1045trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72e78b46b8eab9e2d1ae3aae6000eb8dcb9e2ccae3aae78b32b8c8b38000483aace000120c0e5da389da0397666276a755d9989da9d5768e2769cb98003ae3
noncomputable def c1045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703011318234) c1045trl c1045trr
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596325979693) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d1c599800f11c5998b0f16c5a38b300018000), (unpackWindows 11 3 5 0xb9d6ab9b973001d3aac0e5808baace459c0020000), c1045t⟩
theorem c1045tll_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tll.values = true := by
  decide +kernel
theorem c1045tlr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tlr.values = true := by
  decide +kernel
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596305008068) c1045tll c1045tlr (by decide +kernel) c1045tll_closed c1045tlr_closed
theorem c1045trl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045trl.values = true := by
  decide +kernel
theorem c1045trr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045trr.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703011318234) c1045trl c1045trr (by decide +kernel) c1045trl_closed c1045trr_closed
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596325979693) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 709504677
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f3040c103f30fcc3070f000f3c3000c303003c303c
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3bc330c3b30e3c3bccd30cbfc1cf04fc13334c0e
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 712704677
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0ef0cf30e30c830e3c3b0c1333403c00c3c300307ccd
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 719104677
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13334c3c00c3c3000f00c1
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccf0ef0c830ecc3bf0e
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 725504677
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334fc3cff0f000c1fc0f00c3c000c3f030000f03c3c
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cff30e3c0cff033fccc8330efc0c833323ccc8f30e
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 731904677
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf8ac71740078f15c5d000f18c7174000000320122ce000f094003d631c5d01ef8ac638007bc6318e001ef58c6380002000058c00000000601674800018003ee01e2b2007b8f158e0
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d638bcb000f8ae2f2c0078f12bb300018ae24f88b38000483000f18e2f2c000463891e000158e2478000624c79200011c48e080005712382011601e24780020f1262e
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18ae2b1c463800f03c5478962b1ac6318c40018000), (unpackWindows 6 3 5 0x7808b22ce001c0020000), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 741504677
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cd0307cfcfff0ccd00f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfffefcfbcfef0cfc3e0cfbc32ff34c320cc8f3e
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 744704677
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccf3efcf833ef334c32ccfbcc1c304cc1c0f0030f0c003c0304ccd
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 751104677
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc320cfbf3ef3340c1333403c00c3c30f0f0c32
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 757504677
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333c33430320ccf80cfc000c3f030000f000c1
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 3266312677
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f30cbc33cc3f0c1333403c00c3c300307ccd
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 4546312677
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80c100c3c3000f30c1
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0fc3c8c33f0cc30f
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 5826312677
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13334c3c00c3c3000f00c1
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0f3f0cbc3303cc30f
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 8386312677
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334fc3cff0f000c1fc0f00c3c000c3f030000f03c3c
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cf0f3fc3cc330ffccc8f033fc0c833323cccbf033
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 9666312677
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b38003a25001328c6340004d2518d00000000c8040078e928b000000000601674800018000080001630004c6318d0
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45807491f000118d120c0004a3448300014931e4c0458000382000128c68940020e9262d000149468f48b38000483
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73603621) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d07495251946318c40018000), (unpackWindows 4 3 5 0x116459c0020000), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73603621) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 16066312677
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc33f334c320cffcc1c304cc1c0f0030f0c003c0304ccd
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 17346312677
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0cccf2f3cbc3f30c8ccdf33403c00c3c300307c32
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 18626312677
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f33cfc32f0cfcf3f3340c1333403c00c3c30f0f0c32
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 22466312677
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3043ff0000f03cf0000c3f0300c3c033f0
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc033303ccc30320333403cd03f34f033
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 709568677
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef33bcfdc304cfd30cbffccff0ffcc0f0030f0c003c0ff00c1
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 712768677
noncomputable def c1065tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1065tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010304ffcc3f03fccff3ffc
noncomputable def c1065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1065tll c1065tlr
noncomputable def c1065trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff703dcf04fc1ff070fd
noncomputable def c1065trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff4c32303bcce
noncomputable def c1065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1065trl c1065trr
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065tll_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tll.values = true := by
  decide +kernel
theorem c1065tlr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tlr.values = true := by
  decide +kernel
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1065tll c1065tlr (by decide +kernel) c1065tll_closed c1065tlr_closed
theorem c1065trl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trl.values = true := by
  decide +kernel
theorem c1065trr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trr.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1065trl c1065trr (by decide +kernel) c1065trl_closed c1065trr_closed
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 715968677
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13ff3ffc03043fc00c3c3000f33fc
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30cf00ef3f403230c8cce
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 728768677
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49f12010008393dab00024a4f5c40000000c8040004a4f890000000006016748000180000800016300458077a9c
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b380004830116394a4f8045ca5293e22ea000e578045800038200092949eb40020e527b5011601c9f54046807293e
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597939993509) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x25290e5200e5293c0018000), (unpackWindows 4 3 5 0x116459c0020000), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597939993509) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 731968677
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d6b5cdd001e3857374003c2b5cdd0000000c80407bc2b5ac001ef5ad6b008b38003ca500010ae66f000056b999c03ee01c2ac0002000058c000000006016748000180011601e667007b8e15ac0
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf0ac2ecc003d6b0bb322ce000120c009c2b586600275ad61980078e0cbb322e6000e19800042b064e00015ac19380020e0c62e00015830e08000418c792011601c19380098e15866
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56b5856a3856b5842b000e038300018000), (unpackWindows 6 3 5 0x7808b22ce001c0020000), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 741568677
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfe30c8cfdf3f7c32fff03fc3ff003c00c3c30f0f00c1
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 744768677
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c010ff33fc3ff303c33f3c3000c303000f3cfc
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ccc32f0f8cfef0f4cfdc304cc1f307cfd
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 747968677
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0cbcfd30cbc3e0304ffcfff003c00c3c300ff0cfd
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 757568677
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ccc3233f7cfd33f8ffcfff003c00c3c300ff00c1
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
