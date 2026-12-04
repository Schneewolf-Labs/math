import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3307M : Machine 4 := unpackMachine4 23081036677
noncomputable def c3307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c3307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0343f1ffc4c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c3307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3307tll c3307tlr
noncomputable def c3307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2f0fbf3203cbcf23f37fcdfc34ccdf337c32
noncomputable def c3307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c3307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3307trl c3307trr
noncomputable def c3307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3307tl c3307tr
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3307t⟩
theorem c3307tll_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tll.values = true := by
  decide +kernel
theorem c3307tlr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tlr.values = true := by
  decide +kernel
theorem c3307tl_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3307tll c3307tlr (by decide +kernel) c3307tll_closed c3307tlr_closed
theorem c3307trl_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307trl.values = true := by
  decide +kernel
theorem c3307trr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307trr.values = true := by
  decide +kernel
theorem c3307tr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3307trl c3307trr (by decide +kernel) c3307trl_closed c3307trr_closed
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3307tl c3307tr (by decide +kernel) c3307tl_closed c3307tr_closed
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 3881076677
noncomputable def c3308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfd30c7c3103c4c3c33f0cf000c3c30f3c3cfc
noncomputable def c3308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f03ef0fbc0ffff70320ff73fd3ff7c32
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3308t⟩
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tl.values = true := by
  decide +kernel
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tr.values = true := by
  decide +kernel
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 1321116677
noncomputable def c3309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c40fc00c3c3030f30fc
noncomputable def c3309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc3e33f7cfdf0cbc3e
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3309t⟩
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tl.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tr.values = true := by
  decide +kernel
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 3881116677
noncomputable def c3310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f7c3103c70f133f3cfc00c3c3030f0c31
noncomputable def c3310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf03fb0fef0c803ef0f80cf
noncomputable def c3310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3310tl c3310tr
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3310t⟩
theorem c3310tl_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tl.values = true := by
  decide +kernel
theorem c3310tr_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tr.values = true := by
  decide +kernel
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3310tl c3310tr (by decide +kernel) c3310tl_closed c3310tr_closed
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 7721116677
noncomputable def c3311tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c3311tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1f3c7ff1fff3c31f3f03fc3ff3f31
noncomputable def c3311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3311tll c3311tlr
noncomputable def c3311trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff2fff7c3233f7cfd3ff7f32
noncomputable def c3311trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c3311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3311trl c3311trr
noncomputable def c3311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3311tl c3311tr
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3311t⟩
theorem c3311tll_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tll.values = true := by
  decide +kernel
theorem c3311tlr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tlr.values = true := by
  decide +kernel
theorem c3311tl_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3311tll c3311tlr (by decide +kernel) c3311tll_closed c3311tlr_closed
theorem c3311trl_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311trl.values = true := by
  decide +kernel
theorem c3311trr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311trr.values = true := by
  decide +kernel
theorem c3311tr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3311trl c3311trr (by decide +kernel) c3311trl_closed c3311trr_closed
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3311tl c3311tr (by decide +kernel) c3311tl_closed c3311tr_closed
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 10281116677
noncomputable def c3312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c3312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1fcc40f13ff3ffcf0c4cf1
noncomputable def c3312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3312tll c3312tlr
noncomputable def c3312trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8332fccbcf23ff7ffdfcf4cfdf3f7c32
noncomputable def c3312trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff3fbffe0cf8f3efcf8ccf
noncomputable def c3312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3312trl c3312trr
noncomputable def c3312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3312tl c3312tr
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3312t⟩
theorem c3312tll_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312tll.values = true := by
  decide +kernel
theorem c3312tlr_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312tlr.values = true := by
  decide +kernel
theorem c3312tl_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3312tll c3312tlr (by decide +kernel) c3312tll_closed c3312tlr_closed
theorem c3312trl_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312trl.values = true := by
  decide +kernel
theorem c3312trr_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312trr.values = true := by
  decide +kernel
theorem c3312tr_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3312trl c3312trr (by decide +kernel) c3312trl_closed c3312trr_closed
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3312tl c3312tr (by decide +kernel) c3312tl_closed c3312tr_closed
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 14121116677
noncomputable def c3313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3313t⟩
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  decide +kernel
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 15401116677
noncomputable def c3314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3314t⟩
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  decide +kernel
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 16681116677
noncomputable def c3315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c3030f3cfc
noncomputable def c3315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfef0cbc3e33f8cff
noncomputable def c3315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3315tl c3315tr
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3315t⟩
theorem c3315tl_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315tl.values = true := by
  decide +kernel
theorem c3315tr_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315tr.values = true := by
  decide +kernel
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3315tl c3315tr (by decide +kernel) c3315tl_closed c3315tr_closed
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 20521116677
noncomputable def c3316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1f0f7c313ff3ffc03c4cfcf3f03f000c3c3030f03fc
noncomputable def c3316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfef3fbc32f3f7ffdf0f8ffe
noncomputable def c3316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3316tl c3316tr
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3316t⟩
theorem c3316tl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tl.values = true := by
  decide +kernel
theorem c3316tr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tr.values = true := by
  decide +kernel
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3316tl c3316tr (by decide +kernel) c3316tl_closed c3316tr_closed
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 21801116677
noncomputable def c3317tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e6637ef774b99bf7bddd000a37ddab40005db12812aea000de54b99806fddd2aea0000a04002beedcc4000bbbb7310002800048c000000006017528000180000a001d6900000003281
noncomputable def c3317tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5cef7bbcf015601bef5c05c8dfbbcf0000fbb625c0006eed8970172fdeef3c05c8df79b60172fdde6d80548000382000afdddb94002ef776e501560002a7805cef779b6
noncomputable def c3317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797235985885) c3317tl c3317tr
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdedfbd8dfbdeeefddc6fb806fdddafbb40018000), (unpackWindows 5 3 5 0xb92aea02ac0028000), c3317t⟩
theorem c3317tl_closed : every (GhostNGram.checkLocal c3317M c3317S 2) c3317tl.values = true := by
  decide +kernel
theorem c3317tr_closed : every (GhostNGram.checkLocal c3317M c3317S 2) c3317tr.values = true := by
  decide +kernel
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 2) c3317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797235985885) c3317tl c3317tr (by decide +kernel) c3317tl_closed c3317tr_closed
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 23081116677
noncomputable def c3318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1f0c40f1f0f4cfcf3f03f000c3c3030f0ffc
noncomputable def c3318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0fffcfe0ff83f2fff7c32f0f8ffe
noncomputable def c3318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3318tl c3318tr
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3318t⟩
theorem c3318tl_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tl.values = true := by
  decide +kernel
theorem c3318tr_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tr.values = true := by
  decide +kernel
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3318tl c3318tr (by decide +kernel) c3318tl_closed c3318tr_closed
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 175428677
noncomputable def c3319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c031003c43cfc3f3f3fcfc0c3f0f0fc000c330300c0f3f0fc
noncomputable def c3319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f003fc30ff03e3ccfbf33e3cccbf332f0334f032fc0c8f03e
noncomputable def c3319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c3319tl c3319tr
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c3319t⟩
theorem c3319tl_closed : every (GhostNGram.checkLocal c3319M c3319S 2) c3319tl.values = true := by
  decide +kernel
theorem c3319tr_closed : every (GhostNGram.checkLocal c3319M c3319S 2) c3319tr.values = true := by
  decide +kernel
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 2) c3319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c3319tl c3319tr (by decide +kernel) c3319tl_closed c3319tr_closed
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 175436677
noncomputable def c3320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c3320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03c337c32f0f8303
noncomputable def c3320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3320tl c3320tr
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3320t⟩
theorem c3320tl_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tl.values = true := by
  decide +kernel
theorem c3320tr_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tr.values = true := by
  decide +kernel
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3320tl c3320tr (by decide +kernel) c3320tl_closed c3320tr_closed
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 175500677
noncomputable def c3321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c3321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc32f0f80fdcfc4ff1ffc70fd
noncomputable def c3321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3321tl c3321tr
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3321t⟩
theorem c3321tl_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321tl.values = true := by
  decide +kernel
theorem c3321tr_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321tr.values = true := by
  decide +kernel
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3321tl c3321tr (by decide +kernel) c3321tl_closed c3321tr_closed
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 175516677
noncomputable def c3322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c3322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc03c3f7c32f0f83c3
noncomputable def c3322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3322tl c3322tr
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3322t⟩
theorem c3322tl_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tl.values = true := by
  decide +kernel
theorem c3322tr_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tr.values = true := by
  decide +kernel
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3322tl c3322tr (by decide +kernel) c3322tl_closed c3322tr_closed
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 239372677
noncomputable def c3323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f0cfcf3f0c3c00c0cf0f3c00fc
noncomputable def c3323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0c8c3ef0fbfcd0f373cd3f37032
noncomputable def c3323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3323tl c3323tr
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3323t⟩
theorem c3323tl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tl.values = true := by
  decide +kernel
theorem c3323tr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tr.values = true := by
  decide +kernel
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3323tl c3323tr (by decide +kernel) c3323tl_closed c3323tr_closed
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 239380677
noncomputable def c3324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfc00c40f1f3c0c3c00c0c3033c0cfc
noncomputable def c3324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f032f0cbc3ecf34fcd03370cd0f37fcd
noncomputable def c3324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3324tl c3324tr
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3324t⟩
theorem c3324tl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tl.values = true := by
  decide +kernel
theorem c3324tr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tr.values = true := by
  decide +kernel
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3324tl c3324tr (by decide +kernel) c3324tl_closed c3324tr_closed
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 239420677
noncomputable def c3325tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59d02810000e9c0a04002ba739c0000b39ce7000000003281000a001dab0002e6ce9c000000000600002800058c2b6a001f280002d9d39c0
noncomputable def c3325tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b6a000100db54000038201560000e080568000a9e000139ce0540029f3673500019b3a05400059d38150000e9ce05405680f9b55
noncomputable def c3325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82248321) c3325tl c3325tr
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1f27cda739ba73b3a79b380038000), (unpackWindows 4 3 5 0x2b6a02b40028000), c3325t⟩
theorem c3325tl_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325tl.values = true := by
  decide +kernel
theorem c3325tr_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325tr.values = true := by
  decide +kernel
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82248321) c3325tl c3325tr (by decide +kernel) c3325tl_closed c3325tr_closed
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 239452677
noncomputable def c3326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03c0c8ffdfff7c3203c4cfcf3f3cf000c0cf030f03fd
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3326t⟩
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  decide +kernel
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 239460677
noncomputable def c3327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c0c3c
noncomputable def c3327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0cbc32f0f8ffd33f7cfd0ff7ffd
noncomputable def c3327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3327tl c3327tr
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3327t⟩
theorem c3327tl_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tl.values = true := by
  decide +kernel
theorem c3327tr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tr.values = true := by
  decide +kernel
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3327tl c3327tr (by decide +kernel) c3327tl_closed c3327tr_closed
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 495412677
noncomputable def c3328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3e30c8c0df037c32f3f00fc33f0c3c00c003cf0f00f1
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3328t⟩
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  decide +kernel
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 495428677
noncomputable def c3329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f10fc4cfc00c00f030f3cfc
noncomputable def c3329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03ef034032f0c8c3e
noncomputable def c3329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3329tl c3329tr
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3329t⟩
theorem c3329tl_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tl.values = true := by
  decide +kernel
theorem c3329tr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tr.values = true := by
  decide +kernel
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3329tl c3329tr (by decide +kernel) c3329tl_closed c3329tr_closed
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 495492677
noncomputable def c3330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0f7c3230fbcfc03c40fc00c0c3c33f0c3d
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3330t⟩
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  decide +kernel
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 8303364677
noncomputable def c3331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f30f8c32f0cbc3ef3f00fc33f0c3c00c003cf0f00f1
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3331t⟩
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  decide +kernel
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 10863364677
noncomputable def c3332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80f10fc4cfc00c00f030f3cfc
noncomputable def c3332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0300f8c3ef0fbc03
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3332t⟩
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tl.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tr.values = true := by
  decide +kernel
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 21103364677
noncomputable def c3333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00fcfc03c40fc00c0c3c33f3c32
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3333t⟩
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  decide +kernel
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 23663364677
noncomputable def c3334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef00c0f1f0c8cfc00c0c3cf3f3c3e
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3334t⟩
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334t.values = true := by
  decide +kernel
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 751428677
noncomputable def c3335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337cfc03c7c3c00c3c3030f0cfc
noncomputable def c3335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef0cbc3e0cfbf3e
noncomputable def c3335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3335tl c3335tr
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3335t⟩
theorem c3335tl_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335tl.values = true := by
  decide +kernel
theorem c3335tr_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335tr.values = true := by
  decide +kernel
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3335tl c3335tr (by decide +kernel) c3335tl_closed c3335tr_closed
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 815428677
noncomputable def c3336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1f034cfc00c3c3030f3cfc
noncomputable def c3336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef0c8c3ef0f8f3e
noncomputable def c3336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3336tl c3336tr
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3336t⟩
theorem c3336tl_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336tl.values = true := by
  decide +kernel
theorem c3336tr_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336tr.values = true := by
  decide +kernel
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3336tl c3336tr (by decide +kernel) c3336tl_closed c3336tr_closed
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 1135428677
noncomputable def c3337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c80f320ff3433cd03f34ffcd00fc43cfc003c4303c000c00cf00c3f0f0cd
noncomputable def c3337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcff3f30cfccf3f30ffcff0333c3cc3f3e0ccf80f3e3fcf8fcf3
noncomputable def c3337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3337tl c3337tr
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3337t⟩
theorem c3337tl_closed : every (GhostNGram.checkLocal c3337M c3337S 2) c3337tl.values = true := by
  decide +kernel
theorem c3337tr_closed : every (GhostNGram.checkLocal c3337M c3337S 2) c3337tr.values = true := by
  decide +kernel
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 2) c3337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3337tl c3337tr (by decide +kernel) c3337tl_closed c3337tr_closed
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 6319364677
noncomputable def c3338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c0c3c33f03fc
noncomputable def c3338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cccfe33cbcf2f0fbcfe
noncomputable def c3338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3338tl c3338tr
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3338t⟩
theorem c3338tl_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tl.values = true := by
  decide +kernel
theorem c3338tr_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tr.values = true := by
  decide +kernel
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3338tl c3338tr (by decide +kernel) c3338tl_closed c3338tr_closed
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 12719364677
noncomputable def c3339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbcf2ffcbf320fc7c3203cbffcf3f0ffc3cf00300fc0c3c33f00f1
noncomputable def c3339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f003cc0f3c3fcf3f0cff33fff8cfef3f8ffe00cfff3
noncomputable def c3339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3339tl c3339tr
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3339t⟩
theorem c3339tl_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339tl.values = true := by
  decide +kernel
theorem c3339tr_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339tr.values = true := by
  decide +kernel
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3339tl c3339tr (by decide +kernel) c3339tl_closed c3339tr_closed
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 25519364677
noncomputable def c3340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f0f80f10fc7c3233f3cfc00c03f030f0ffc
noncomputable def c3340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ff3fbffef0cccff
noncomputable def c3340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3340tl c3340tr
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3340t⟩
theorem c3340tl_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tl.values = true := by
  decide +kernel
theorem c3340tr_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tr.values = true := by
  decide +kernel
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3340tl c3340tr (by decide +kernel) c3340tl_closed c3340tr_closed
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 8943364677
noncomputable def c3341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0cf0f3c00c0c3cf0f3f3c
noncomputable def c3341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccff0f8cfef0c8cf2f3cbcfe
noncomputable def c3341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3341tl c3341tr
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3341t⟩
theorem c3341tl_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341tl.values = true := by
  decide +kernel
theorem c3341tr_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341tr.values = true := by
  decide +kernel
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3341tl c3341tr (by decide +kernel) c3341tl_closed c3341tr_closed
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 11503364677
noncomputable def c3342tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff0f3c00c00f030f0cfc
noncomputable def c3342tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf320fc7c320ccbcf2
noncomputable def c3342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3342tll c3342tlr
noncomputable def c3342trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfffe3cfbf3ef3fbc33
noncomputable def c3342trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c3342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3342trl c3342trr
noncomputable def c3342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3342tl c3342tr
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3342t⟩
theorem c3342tll_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tll.values = true := by
  decide +kernel
theorem c3342tlr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tlr.values = true := by
  decide +kernel
theorem c3342tl_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3342tll c3342tlr (by decide +kernel) c3342tll_closed c3342tlr_closed
theorem c3342trl_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342trl.values = true := by
  decide +kernel
theorem c3342trr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342trr.values = true := by
  decide +kernel
theorem c3342tr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3342trl c3342trr (by decide +kernel) c3342trl_closed c3342trr_closed
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3342tl c3342tr (by decide +kernel) c3342tl_closed c3342tr_closed
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 21743364677
noncomputable def c3343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3343t⟩
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343t.values = true := by
  decide +kernel
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 24303364677
noncomputable def c3344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cc0f1f0c8cfc00c0c3cf3f3c3e
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3344t⟩
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  decide +kernel
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 1337036677
noncomputable def c3345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cccdf0cbc3e33f00f100c00f030f03f1
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3345t⟩
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345t.values = true := by
  decide +kernel
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 2617036677
noncomputable def c3346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc32f0f80f100c0c3c33f0ccd
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3346t⟩
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346t.values = true := by
  decide +kernel
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 3897036677
noncomputable def c3347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfefff83f2f0c80f2f0f8ccd03c43f133f00300fc0c3c3ff0fcd
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3347t⟩
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  decide +kernel
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 7737036677
noncomputable def c3348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f13334cfc00c0c3c3cf0ffc
noncomputable def c3348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfefffbc3efccbcf2ffcbf3e
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3348t⟩
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  decide +kernel
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 10297036677
noncomputable def c3349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10fc4ccd3cf0cfc00c00f030f0ffc
noncomputable def c3349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcfbcfefffbff2f0cbf32f3cbc3e
noncomputable def c3349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3349tl c3349tr
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3349t⟩
theorem c3349tl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tl.values = true := by
  decide +kernel
theorem c3349tr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tr.values = true := by
  decide +kernel
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3349tl c3349tr (by decide +kernel) c3349tl_closed c3349tr_closed
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 15417036677
noncomputable def c3350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0c8ccdf337c3e33c7cfc03c7c3c00c0c3c33f3cf1
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3350t⟩
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  decide +kernel
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 20537036677
noncomputable def c3351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff00f10fc4f3c00c00f030f0cfc
noncomputable def c3351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfbcfefffbff2f0cbf32f3cbc3e
noncomputable def c3351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3351tl c3351tr
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3351t⟩
theorem c3351tl_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tl.values = true := by
  decide +kernel
theorem c3351tr_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tr.values = true := by
  decide +kernel
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3351tl c3351tr (by decide +kernel) c3351tl_closed c3351tr_closed
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 21817036677
noncomputable def c3352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f13334cfc00c0c3c3cf0ffc
noncomputable def c3352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcfefffbc3efccbcf2ffcbf3e
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3352t⟩
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tl.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tr.values = true := by
  decide +kernel
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 23097036677
noncomputable def c3353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10fc4ccd3cf0cfc00c03f030f0ffc
noncomputable def c3353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfbcfefffbff2fcc80f2f3cbc3e
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3353t⟩
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  decide +kernel
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 3897116677
noncomputable def c3354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc32f0f80fe03c43f100c0c3c33f0cfd
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3354t⟩
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  decide +kernel
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 7737116677
noncomputable def c3355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3ff00f133f4f3c00c033030f0cfc
noncomputable def c3355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcfefffbc3efccbcf2ffcbf3e
noncomputable def c3355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3355tl c3355tr
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3355t⟩
theorem c3355tl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tl.values = true := by
  decide +kernel
theorem c3355tr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tr.values = true := by
  decide +kernel
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3355tl c3355tr (by decide +kernel) c3355tl_closed c3355tr_closed
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 10297116677
noncomputable def c3356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f10fc4cfd3cf0cfc00c00f030f0ffc
noncomputable def c3356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffcfbcfefffbff20ccbf32f3cbc3e
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3356t⟩
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tl.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tr.values = true := by
  decide +kernel
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 14137116677
noncomputable def c3357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0f80f100c0c3c33f0cfd
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3357t⟩
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  decide +kernel
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 15417116677
noncomputable def c3358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0f80f100c0c3c33f0cfd
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3358t⟩
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358t.values = true := by
  decide +kernel
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 20537116677
noncomputable def c3359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83fff0f8ffdf0cbcfe0fc4ffc03c4c3c00c03f033f0cfd
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3359t⟩
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359t.values = true := by
  decide +kernel
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 21817116677
noncomputable def c3360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e3ff7c32f3f80f10fc4cfc00c0c3c3ff0cfd
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3360t⟩
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  decide +kernel
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 23097116677
noncomputable def c3361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff3fbffe0fc8ffdf0cbc3e0fc4ffc03c4c3c00c03f033f0cfd
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3361t⟩
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  decide +kernel
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 60164677
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffe0ff8ffe33f83f2f0fbcfe0fc4ffc03c4c3c00c03f033f3c32
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 2623388677
noncomputable def c3363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c3363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333c0323fc7ff1c037c32
noncomputable def c3363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3363tl c3363tr
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3363t⟩
theorem c3363tl_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tl.values = true := by
  decide +kernel
theorem c3363tr_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tr.values = true := by
  decide +kernel
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3363tl c3363tr (by decide +kernel) c3363tl_closed c3363tr_closed
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 2623428677
noncomputable def c3364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc3e033fc3200c8c3230f800d03c43f103f003003c0c3c33f300d
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  decide +kernel
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 2623508677
noncomputable def c3365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd0fc703d03f43fc3ff0c3c00c03f033f00f1
noncomputable def c3365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3ffbffe333fc3e33f83f2f0c8cf23fcbcfe
noncomputable def c3365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3365tl c3365tr
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3365t⟩
theorem c3365tl_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tl.values = true := by
  decide +kernel
theorem c3365tr_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tr.values = true := by
  decide +kernel
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3365tl c3365tr (by decide +kernel) c3365tl_closed c3365tr_closed
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 4159364677
noncomputable def c3366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f130f0cfc00c00f0c3c3cfc
noncomputable def c3366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcc3c03cccfc0fbc3effc4032f0c8cc3
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3366t⟩
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tl.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tr.values = true := by
  decide +kernel
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 4287364677
noncomputable def c3367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f8ff2ffc8cf2f0cbf32f3c8ffc33f03fc0cf00300cc0c3c3cf00f1
noncomputable def c3367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3c3c3fff8cc33f0f3fef3f83fec3fb33efcf80fe33f8ffe
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3367t⟩
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  decide +kernel
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 4415364677
noncomputable def c3368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffc83320fc7c32fcc8cfc3ff0c3c00c00f03cf00f1
noncomputable def c3368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccc3fff80c33f0f0fef3fb33ef0f833efcfb3fe
noncomputable def c3368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3368tl c3368tr
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3368t⟩
theorem c3368tl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tl.values = true := by
  decide +kernel
theorem c3368tr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tr.values = true := by
  decide +kernel
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3368tl c3368tr (by decide +kernel) c3368tl_closed c3368tr_closed
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 4479364677
noncomputable def c3369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f1f0c80f233f0ffc00c03f030f00f1
noncomputable def c3369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cfc30c3cccfcffbffef0fb0fef3f8cc3
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3369t⟩
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  decide +kernel
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 4927364677
noncomputable def c3370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc7c32c0f83fc3ff0c3c00c03f033f00f1
noncomputable def c3370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0fccff3333cffefff83fe33fbcfecff8cf3
noncomputable def c3370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3370tl c3370tr
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3370t⟩
theorem c3370tl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tl.values = true := by
  decide +kernel
theorem c3370tr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tr.values = true := by
  decide +kernel
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3370tl c3370tr (by decide +kernel) c3370tl_closed c3370tr_closed
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 5055364677
noncomputable def c3371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f83f1f0c83f233f0ffc00c03f030f00f1
noncomputable def c3371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f33fccccfcffbffec3fbcfe0ff8cf3
noncomputable def c3371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3371tl c3371tr
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3371t⟩
theorem c3371tl_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tl.values = true := by
  decide +kernel
theorem c3371tr_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tr.values = true := by
  decide +kernel
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3371tl c3371tr (by decide +kernel) c3371tl_closed c3371tr_closed
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 5375364677
noncomputable def c3372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c3372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333fc323fc7ff100cbc3e
noncomputable def c3372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3372tl c3372tr
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3372t⟩
theorem c3372tl_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tl.values = true := by
  decide +kernel
theorem c3372tr_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tr.values = true := by
  decide +kernel
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3372tl c3372tr (by decide +kernel) c3372tl_closed c3372tr_closed
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 5567364677
noncomputable def c3373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fc3ef3c7c32000f0f1f3f00f1f0f0030c0c0c3c33f0cf1
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3373t⟩
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  decide +kernel
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 6207364677
noncomputable def c3374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c3374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc3e3fc7ff1f0c8033
noncomputable def c3374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3374tl c3374tr
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3374t⟩
theorem c3374tl_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tl.values = true := by
  decide +kernel
theorem c3374tr_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tr.values = true := by
  decide +kernel
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3374tl c3374tr (by decide +kernel) c3374tl_closed c3374tr_closed
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 7743364677
noncomputable def c3375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf23ff00f1f0c8f3c33f0c3c00c03300cf03fc
noncomputable def c3375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cffefff8ccffcf8cfe3fcbff2f0fbcfe
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3375t⟩
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tl.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tr.values = true := by
  decide +kernel
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 9023388677
noncomputable def c3376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fffe333fc3e03c83f2f3f830d03c43f133f00300fc0c3c3ff3c32
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3376t⟩
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  decide +kernel
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 9023428677
noncomputable def c3377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f10fc430d3cf0cfc00c00f030f0ffc
noncomputable def c3377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333fc3efccbcf2ffcbf3e
noncomputable def c3377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3377tl c3377tr
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3377t⟩
theorem c3377tl_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tl.values = true := by
  decide +kernel
theorem c3377tr_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tr.values = true := by
  decide +kernel
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3377tl c3377tr (by decide +kernel) c3377tl_closed c3377tr_closed
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 9023508677
noncomputable def c3378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10fc433d3cf0cfc00c03f030f0ffc
noncomputable def c3378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333fc3e03cbcf2ffcbf3e
noncomputable def c3378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3378tl c3378tr
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3378t⟩
theorem c3378tl_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tl.values = true := by
  decide +kernel
theorem c3378tr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tr.values = true := by
  decide +kernel
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3378tl c3378tr (by decide +kernel) c3378tl_closed c3378tr_closed
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 10367364677
noncomputable def c3379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0f3c03f0c3c00c00f000f033c
noncomputable def c3379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc83323cc8c323ff00f10fc7c32
noncomputable def c3379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c3379tll c3379tlr
noncomputable def c3379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3ef3c8ff2ffcbc3e
noncomputable def c3379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c0c3f3f8ffefff80cf
noncomputable def c3379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3379trl c3379trr
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3379t⟩
theorem c3379tll_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tll.values = true := by
  decide +kernel
theorem c3379tlr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tlr.values = true := by
  decide +kernel
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c3379tll c3379tlr (by decide +kernel) c3379tll_closed c3379tlr_closed
theorem c3379trl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379trl.values = true := by
  decide +kernel
theorem c3379trr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379trr.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3379trl c3379trr (by decide +kernel) c3379trl_closed c3379trr_closed
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 10495364677
noncomputable def c3380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8cfc00c0c3c3cf0ffc
noncomputable def c3380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80c3333ff3e00fbc3e0cfbcfe
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3380t⟩
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tl.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tr.values = true := by
  decide +kernel
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 10559364677
noncomputable def c3381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc80f10fc40323cf0cfc00c00f030f0ffc
noncomputable def c3381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c0c3003c30ffcfbcfeffcbc3e0cfbffe
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3381t⟩
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tl.values = true := by
  decide +kernel
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tr.values = true := by
  decide +kernel
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 10687364677
noncomputable def c3382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323ff00f1f0c8f3c00c033030f0cfc
noncomputable def c3382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80c3333ff3effcbc3e0cfbcfe
noncomputable def c3382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3382tl c3382tr
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3382t⟩
theorem c3382tl_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tl.values = true := by
  decide +kernel
theorem c3382tr_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tr.values = true := by
  decide +kernel
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3382tl c3382tr (by decide +kernel) c3382tl_closed c3382tr_closed
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 10815364677
noncomputable def c3383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c3383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe030cccf0cfbf3ef3cbff2f0fbcfe
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3383t⟩
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tl.values = true := by
  decide +kernel
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tr.values = true := by
  decide +kernel
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 10879364677
noncomputable def c3384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf233f0ffc00c0c3c3cf00f1
noncomputable def c3384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c0c0c3333fffe0cfbf3ef3f8003
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3384t⟩
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tl.values = true := by
  decide +kernel
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tr.values = true := by
  decide +kernel
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 11007364677
noncomputable def c3385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8cfc00c0c3c3cf0ffc
noncomputable def c3385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333fcfef0f833efcfbffe
noncomputable def c3385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3385tl c3385tr
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3385t⟩
theorem c3385tl_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tl.values = true := by
  decide +kernel
theorem c3385tr_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tr.values = true := by
  decide +kernel
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3385tl c3385tr (by decide +kernel) c3385tl_closed c3385tr_closed
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 11135364677
noncomputable def c3386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf20fc7c320cc8cfc3ff0c3c00c00f03cf00f1
noncomputable def c3386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe03cc0cf3cfbf3e30fbc3e0cfbcfe
noncomputable def c3386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3386tl c3386tr
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3386t⟩
theorem c3386tl_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tl.values = true := by
  decide +kernel
theorem c3386tr_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tr.values = true := by
  decide +kernel
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3386tl c3386tr (by decide +kernel) c3386tl_closed c3386tr_closed
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 11199364677
noncomputable def c3387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf233f0ffc00c0c3c3cf00f1
noncomputable def c3387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccff3fbffef0f833efcf80f3
noncomputable def c3387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3387tl c3387tr
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3387t⟩
theorem c3387tl_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387tl.values = true := by
  decide +kernel
theorem c3387tr_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387tr.values = true := by
  decide +kernel
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3387tl c3387tr (by decide +kernel) c3387tl_closed c3387tr_closed
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 11327364677
noncomputable def c3388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c3388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3388tl c3388tr
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3388t⟩
theorem c3388tl_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388tl.values = true := by
  decide +kernel
theorem c3388tr_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388tr.values = true := by
  decide +kernel
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3388tl c3388tr (by decide +kernel) c3388tl_closed c3388tr_closed
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 11391364677
noncomputable def c3389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3203c43f1f0c8cfc00c0c3c3cf0ffc
noncomputable def c3389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c3389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3389tl c3389tr
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3389t⟩
theorem c3389tl_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tl.values = true := by
  decide +kernel
theorem c3389tr_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tr.values = true := by
  decide +kernel
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3389tl c3389tr (by decide +kernel) c3389tl_closed c3389tr_closed
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 11455364677
noncomputable def c3390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe03ccccf0cfbf3e0fcbff2f0fbcfe
noncomputable def c3390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3390tl c3390tr
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3390t⟩
theorem c3390tl_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tl.values = true := by
  decide +kernel
theorem c3390tr_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tr.values = true := by
  decide +kernel
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3390tl c3390tr (by decide +kernel) c3390tl_closed c3390tr_closed
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 11519364677
noncomputable def c3391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8cfc00c0c3c3cf0ffc
noncomputable def c3391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc3f3333fcfef0f833efcfbffe
noncomputable def c3391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3391tl c3391tr
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3391t⟩
theorem c3391tl_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tl.values = true := by
  decide +kernel
theorem c3391tr_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tr.values = true := by
  decide +kernel
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3391tl c3391tr (by decide +kernel) c3391tl_closed c3391tr_closed
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 11775364677
noncomputable def c3392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc80f10fc40323cf0cfc00c00f030f0ffc
noncomputable def c3392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0030c3cccffcfbcfef3cbff2f0fbffe
noncomputable def c3392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3392tl c3392tr
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3392t⟩
theorem c3392tl_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tl.values = true := by
  decide +kernel
theorem c3392tr_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tr.values = true := by
  decide +kernel
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3392tl c3392tr (by decide +kernel) c3392tl_closed c3392tr_closed
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 11967364677
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8cfc00c0c3c3cf0ffc
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fffef0fbf3ef3f8003
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 12095364677
noncomputable def c3394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10fc40323cf0cfc00c00f030f0ffc
noncomputable def c3394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0030c3cccffcfbcfef3cbff2f0fbffe
noncomputable def c3394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3394tl c3394tr
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3394t⟩
theorem c3394tl_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tl.values = true := by
  decide +kernel
theorem c3394tr_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tr.values = true := by
  decide +kernel
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3394tl c3394tr (by decide +kernel) c3394tl_closed c3394tr_closed
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 12607364677
noncomputable def c3395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c3395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c3395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3395tl c3395tr
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3395t⟩
theorem c3395tl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tl.values = true := by
  decide +kernel
theorem c3395tr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tr.values = true := by
  decide +kernel
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3395tl c3395tr (by decide +kernel) c3395tl_closed c3395tr_closed
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 12671364677
noncomputable def c3396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8cfc00c0c3c3cf0ffc
noncomputable def c3396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fffef0fbf3ef3f8033
noncomputable def c3396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3396tl c3396tr
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396tl_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tl.values = true := by
  decide +kernel
theorem c3396tr_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tr.values = true := by
  decide +kernel
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3396tl c3396tr (by decide +kernel) c3396tl_closed c3396tr_closed
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 12735364677
noncomputable def c3397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0330c3cccffcfbcfef3cbff2f0fbffe
noncomputable def c3397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3397tl c3397tr
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3397t⟩
theorem c3397tl_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tl.values = true := by
  decide +kernel
theorem c3397tr_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tr.values = true := by
  decide +kernel
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3397tl c3397tr (by decide +kernel) c3397tl_closed c3397tr_closed
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 15423436677
noncomputable def c3398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f037c3103c4cf1f0f0cfc00c3c3030f3cfc
noncomputable def c3398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcf3ffcfccff30ffc3ff337c32f0f833f
noncomputable def c3398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3398tl c3398tr
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3398t⟩
theorem c3398tl_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tl.values = true := by
  decide +kernel
theorem c3398tr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tr.values = true := by
  decide +kernel
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3398tl c3398tr (by decide +kernel) c3398tl_closed c3398tr_closed
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 18495364677
noncomputable def c3399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc0330fc0ff30f80f1f0c8cfc00c0c3cf3f3c3e
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3399t⟩
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  decide +kernel
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 19135364677
noncomputable def c3400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfef0cbc3ef3f003030f0cfc03c7cfe
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3400t⟩
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  decide +kernel
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 20543364677
noncomputable def c3401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4ffc03c4cfc00c03f030f03fc
noncomputable def c3401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c3401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3401tl c3401tr
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3401t⟩
theorem c3401tl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tl.values = true := by
  decide +kernel
theorem c3401tr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tr.values = true := by
  decide +kernel
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3401tl c3401tr (by decide +kernel) c3401tl_closed c3401tr_closed
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 21823428677
noncomputable def c3402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10fc43cd3cf0cfc00c00f030f0ffc
noncomputable def c3402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33ffc3efccbcf2ffcbf3e
noncomputable def c3402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3402tl c3402tr
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3402t⟩
theorem c3402tl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tl.values = true := by
  decide +kernel
theorem c3402tr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tr.values = true := by
  decide +kernel
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3402tl c3402tr (by decide +kernel) c3402tl_closed c3402tr_closed
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 21823508677
noncomputable def c3403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0fbc320fcbcfe0fc4ffc03c4c3c00c03f033f03fd
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  decide +kernel
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 23167364677
noncomputable def c3404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8ffc03c43f103f0cfc00c03f030f03fc
noncomputable def c3404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3c303fccff0ff8ffef0f8cfef3fbffe
noncomputable def c3404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3404tl c3404tr
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3404t⟩
theorem c3404tl_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tl.values = true := by
  decide +kernel
theorem c3404tr_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tr.values = true := by
  decide +kernel
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3404tl c3404tr (by decide +kernel) c3404tl_closed c3404tr_closed
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 23295364677
noncomputable def c3405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff83c303c7c3200c0c3c33f3c3e
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3405t⟩
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  decide +kernel
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 23359364677
noncomputable def c3406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f1f0c8cfc00c03f030f0ffc
noncomputable def c3406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c3f3f83fefff80ff
noncomputable def c3406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3406tl c3406tr
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3406t⟩
theorem c3406tl_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tl.values = true := by
  decide +kernel
theorem c3406tr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tr.values = true := by
  decide +kernel
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3406tl c3406tr (by decide +kernel) c3406tl_closed c3406tr_closed
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 23487364677
noncomputable def c3407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323ff00f1f0c8f3c00c033030f0cfc
noncomputable def c3407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff83c333ffcfeffcbc3efcf83fe
noncomputable def c3407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3407tl c3407tr
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3407t⟩
theorem c3407tl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tl.values = true := by
  decide +kernel
theorem c3407tr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tr.values = true := by
  decide +kernel
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3407tl c3407tr (by decide +kernel) c3407tl_closed c3407tr_closed
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 23615364677
noncomputable def c3408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c3408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe0f0ccfffcfbcfef3cbff2f0f83fe
noncomputable def c3408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3408tl c3408tr
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3408t⟩
theorem c3408tl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tl.values = true := by
  decide +kernel
theorem c3408tr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tr.values = true := by
  decide +kernel
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3408tl c3408tr (by decide +kernel) c3408tl_closed c3408tr_closed
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 23679364677
noncomputable def c3409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf233f0ffc00c0c3c3cf00f1
noncomputable def c3409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0c0c3c333ffffefcfbcfe0ff8003
noncomputable def c3409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3409tl c3409tr
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3409t⟩
theorem c3409tl_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tl.values = true := by
  decide +kernel
theorem c3409tr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tr.values = true := by
  decide +kernel
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3409tl c3409tr (by decide +kernel) c3409tl_closed c3409tr_closed
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 23807364677
noncomputable def c3410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef3f83fe0fcc0f1f0c8cfc00c0c3c3ff3c3e
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3410t⟩
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  decide +kernel
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 23935364677
noncomputable def c3411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f1f0c8cfc00c03f030f0ffc
noncomputable def c3411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcffe33fbcfe0ffbffe
noncomputable def c3411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3411tl c3411tr
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3411t⟩
theorem c3411tl_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tl.values = true := by
  decide +kernel
theorem c3411tr_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tr.values = true := by
  decide +kernel
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3411tl c3411tr (by decide +kernel) c3411tl_closed c3411tr_closed
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 23999364677
noncomputable def c3412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fe0fcccff03c7c3200c0c3c33f3c3e
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3412t⟩
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  decide +kernel
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 24127364677
noncomputable def c3413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ffbc3ef3fbffe0fc4ffc03c4c3c00c03f033f3c32
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3413t⟩
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  decide +kernel
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 24191364677
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f3f0c80f10fc4cfc00c0c3c3ff3c3e
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 24255364677
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fef0fbcfefffbc3203c43f133f00300fc0c3c3ff03f2
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 24319364677
noncomputable def c3416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f83fe0fcc0f100c0c3c33f3c32
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  decide +kernel
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 24767364677
noncomputable def c3417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323ff00f1f0c8f3c00c033030f0cfc
noncomputable def c3417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0ccff0fffcfeffcbc3efcfbffe
noncomputable def c3417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3417tl c3417tr
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3417t⟩
theorem c3417tl_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tl.values = true := by
  decide +kernel
theorem c3417tr_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tr.values = true := by
  decide +kernel
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3417tl c3417tr (by decide +kernel) c3417tl_closed c3417tr_closed
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 24895364677
noncomputable def c3418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c3418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3fffcfbcfef3cbff2f0fbffe
noncomputable def c3418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3418tl c3418tr
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3418t⟩
theorem c3418tl_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tl.values = true := by
  decide +kernel
theorem c3418tr_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tr.values = true := by
  decide +kernel
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3418tl c3418tr (by decide +kernel) c3418tl_closed c3418tr_closed
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 25407364677
noncomputable def c3419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f83f30fc4ffc03c4c3c00c03f033f3c32
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3419t⟩
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  decide +kernel
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 25471364677
noncomputable def c3420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfcfefff8cfff0c80f10fc4cfc00c0c3c3ff3c3e
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3420t⟩
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  decide +kernel
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 25535364677
noncomputable def c3421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef0fbcfe0fcfc3203c43f133f00300fc0c3c3ff03f2
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3421t⟩
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421t.values = true := by
  decide +kernel
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 543548677
noncomputable def c3422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c00ec038003333403200c0c3c03c7c32
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3422t⟩
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  decide +kernel
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 447548677
noncomputable def c3423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20f34fcdf0c8f3c03c4c3c00c03300cf0ccd
noncomputable def c3423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c3fecff8cc3ccf80fe3fcbff2c0fb0fe
noncomputable def c3423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3423tl c3423tr
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3423t⟩
theorem c3423tl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tl.values = true := by
  decide +kernel
theorem c3423tr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tr.values = true := by
  decide +kernel
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3423tl c3423tr (by decide +kernel) c3423tl_closed c3423tr_closed
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 575548677
noncomputable def c3424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323f37c320cc80f100c0c3c3cf0ccd
noncomputable def c3424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff80c3330f33effcb03e0cfb0fe
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3424t⟩
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tl.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tr.values = true := by
  decide +kernel
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 20495556677
noncomputable def c3425tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f003fc003f0000c030f03c3c033f0
noncomputable def c3425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3430cd00f3400f10c0f033fc0fff00ff1
noncomputable def c3425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3425tll c3425tlr
noncomputable def c3425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0ffc00ff300ffc03f3cf383fcd3c0c8f0ce3ff38c0ff
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3425t⟩
theorem c3425tll_closed : every (GhostNGram.checkLocal c3425M c3425S 2) c3425tll.values = true := by
  decide +kernel
theorem c3425tlr_closed : every (GhostNGram.checkLocal c3425M c3425S 2) c3425tlr.values = true := by
  decide +kernel
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 2) c3425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3425tll c3425tlr (by decide +kernel) c3425tll_closed c3425tlr_closed
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 2) c3425tr.values = true := by
  decide +kernel
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 2) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 23055556677
noncomputable def c3426tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf340ff10c3343ffc000c0303c0cff000f1
noncomputable def c3426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc803f20cfc830f203f343fcd3c0c8f0f2
noncomputable def c3426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3426tll c3426tlr
noncomputable def c3426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0ffc00ff300ffc03f3cf383ff23ffc8f0ce3ff38c0ff
noncomputable def c3426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3426tl c3426tr
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3426t⟩
theorem c3426tll_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426tll.values = true := by
  decide +kernel
theorem c3426tlr_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426tlr.values = true := by
  decide +kernel
theorem c3426tl_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3426tll c3426tlr (by decide +kernel) c3426tll_closed c3426tlr_closed
theorem c3426tr_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426tr.values = true := by
  decide +kernel
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3426tl c3426tr (by decide +kernel) c3426tl_closed c3426tr_closed
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 23087556677
noncomputable def c3427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fc00ff3c3f830f200fc8c03f00f340ff10c33433fc000c0303c003c4f032
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3427t⟩
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427t.values = true := by
  decide +kernel
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 24706756677
noncomputable def c3428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20f34fcdf0c8f3c03c4c3c00c03300cf0ccd
noncomputable def c3428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff0f0cfc33fcbff2330f03f
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3428t⟩
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tl.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tr.values = true := by
  decide +kernel
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 2772677
noncomputable def c3429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff2fcc8fcdf0c8cf23334f3c03c4c3c00c03300cf03cd
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3429t⟩
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  decide +kernel
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 79588677
noncomputable def c3430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fc003c7333c3ccf000fc0c0f3303c000c30030000f0333c
noncomputable def c3430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd0cf3400cdc033430cd333c43cf1303c40cf1c33c73cf1
noncomputable def c3430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3430tll c3430tlr
noncomputable def c3430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ec0c38f0f2fc3c8300e00ccb03323cf3430323c0c8c332
noncomputable def c3430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0c00c3c030c03c30fc3b3f0e03c3b0f0e33c38c003
noncomputable def c3430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c3430trl c3430trr
noncomputable def c3430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c3430tl c3430tr
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c3430t⟩
theorem c3430tll_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tll.values = true := by
  decide +kernel
theorem c3430tlr_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tlr.values = true := by
  decide +kernel
theorem c3430tl_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3430tll c3430tlr (by decide +kernel) c3430tll_closed c3430tlr_closed
theorem c3430trl_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430trl.values = true := by
  decide +kernel
theorem c3430trr_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430trr.values = true := by
  decide +kernel
theorem c3430tr_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c3430trl c3430trr (by decide +kernel) c3430trl_closed c3430trr_closed
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c3430tl c3430tr (by decide +kernel) c3430tl_closed c3430tr_closed
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 143588677
noncomputable def c3431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300cbc320c3800d00c0c3c03c4ccd
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3431t⟩
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  decide +kernel
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 207588677
noncomputable def c3432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00e0c38003333403200c0c3c03c7c32
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3432t⟩
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  decide +kernel
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 399588677
noncomputable def c3433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3ffcbf32f3c830e3f340f13334c3c00c03303cf3c32
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3433t⟩
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  decide +kernel
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 463588677
noncomputable def c3434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f13334c3c00c0cf03fc0f3c
noncomputable def c3434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c30e030fcf2f0c8332fccbff2
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3434t⟩
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tl.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tr.values = true := by
  decide +kernel
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 527588677
noncomputable def c3435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3ffcbf32f3c830ef0c8ccd3f34f3c00c0c3c03c4332
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3435t⟩
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  decide +kernel
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 591588677
noncomputable def c3436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30c0c0c30c3bcf2ffc8003f0c8ccd3f34f3c00c0c3c03c7f32
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3436t⟩
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  decide +kernel
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 719588677
noncomputable def c3437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f0c830e03c403030f0ccd
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3437t⟩
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  decide +kernel
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 783588677
noncomputable def c3438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f3f0c800e0c380f13034c3c00c3c3030c4ccd
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3438t⟩
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  decide +kernel
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 1103588677
noncomputable def c3439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c3439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f3f03830e3337ccdf0c8f0e
noncomputable def c3439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3439tl c3439tr
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3439t⟩
theorem c3439tl_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tl.values = true := by
  decide +kernel
theorem c3439tr_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439tr.values = true := by
  decide +kernel
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3439tl c3439tr (by decide +kernel) c3439tl_closed c3439tr_closed
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 1231588677
noncomputable def c3440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc30e03ccccd00c0c3c03c7c32
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3440t⟩
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  decide +kernel
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 95588677
noncomputable def c3441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e000fcf2f0cbf32ffc80f13334c3c00c03303cf0fcd
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3441t⟩
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  decide +kernel
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 159588677
noncomputable def c3442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c3442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf2ffc830ef0c833233343cd3f37f32
noncomputable def c3442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3442tl c3442tr
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3442t⟩
theorem c3442tl_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442tl.values = true := by
  decide +kernel
theorem c3442tr_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442tr.values = true := by
  decide +kernel
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3442tl c3442tr (by decide +kernel) c3442tl_closed c3442tr_closed
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 223588677
noncomputable def c3443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc38003f3c8332fccbff200c8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3443t⟩
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  decide +kernel
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 415588677
noncomputable def c3444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38003fccbcf2ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3444t⟩
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444t.values = true := by
  decide +kernel
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 479588677
noncomputable def c3445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c3c00c0c303cc0f3c
noncomputable def c3445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff20c3bf323f37c320ccbcf2
noncomputable def c3445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3445tl c3445tr
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3445t⟩
theorem c3445tl_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tl.values = true := by
  decide +kernel
theorem c3445tr_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tr.values = true := by
  decide +kernel
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3445tl c3445tr (by decide +kernel) c3445tl_closed c3445tr_closed
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 543588677
noncomputable def c3446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e000fcf2f0cbf32ffc8ccd3f34f3c00c0c3c03c4032
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3446t⟩
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  decide +kernel
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 607588677
noncomputable def c3447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38003fccbcf2ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3447t⟩
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447t.values = true := by
  decide +kernel
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 735588677
noncomputable def c3448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff20c3bf32f0c8332f3c8ccd03c40cd30f003030c0f303cf0fcd
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3448t⟩
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  decide +kernel
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 799588677
noncomputable def c3449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130f0f3c30c7cf000c3c30fcc3ff0
noncomputable def c3449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff20c3bf323334fcdf0cbcf2
noncomputable def c3449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3449tl c3449tr
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3449t⟩
theorem c3449tl_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tl.values = true := by
  decide +kernel
theorem c3449tr_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tr.values = true := by
  decide +kernel
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3449tl c3449tr (by decide +kernel) c3449tl_closed c3449tr_closed
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 863588677
noncomputable def c3450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff20c3bf320cc8f32f3c8c323334fcd03c403030f0f3c0337c32
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3450t⟩
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450t.values = true := by
  decide +kernel
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 1119588677
noncomputable def c3451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38033fccbcf2ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3451t⟩
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  decide +kernel
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 1247588677
noncomputable def c3452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30c3bcf2ffc8033f0c8ccd3f34f3c00c0c3c03c7f32
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3452t⟩
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  decide +kernel
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 111588677
noncomputable def c3453tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xb9a85ed747ea1d28571faafa215c2e6497b5d2398000d1c0000000c0001400090c2d40003470015740d1c
noncomputable def c3453tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xa1740b401401ce2500049740b400000c5017ea67086f236a5c21bc7ea97086f000101c501
noncomputable def c3453tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152095695292) c3453tlll c3453tllr
noncomputable def c3453tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x8da665c215faaf670857ea1e5c214b9b0be87d2e600748d639801d2350055dd48d639b0be87d
noncomputable def c3453tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x98d0001c0852400070250d0001c0a6b685f28d8da965c215faa5970859ad497ca366b70bf28d
noncomputable def c3453tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135989391493) c3453tlrl c3453tlrr
noncomputable def c3453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 48586936885) c3453tll c3453tlr
noncomputable def c3453trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x9adbe88d7802c7497529ad1d28d7853685dd420001ce2c58001d48b1614d497750aa8401e54a
noncomputable def c3453trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x2e65f27eda67d9c2faa99f970beaad8efa179a00b1d25e6ad8c74979a00bbe85e6aa870bd9a2
noncomputable def c3453trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 195661934442) c3453trll c3453trlr
noncomputable def c3453trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xaa1665970aa847965c26a1665970aa86f665c22e6bf27eda39afc9fb66a1bd99709a847965c2
noncomputable def c3453trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x99fc2fab2e67d25eacb99fa17ab2c02d77664baa1965970802c01d43bb63007992ed8f0bdaa3
noncomputable def c3453trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 113923155394) c3453trrl c3453trrr
noncomputable def c3453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152898936758) c3453trl c3453trr
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 24381186) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 6 0x970670c2fbe89656651e55ddbd9a174971d25d0007000), (unpackWindows 11 2 6 0x9ad7ea8e62e6b6399f8da2d400b005000), c3453t⟩
theorem c3453tlll_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tlll.values = true := by
  decide +kernel
theorem c3453tllr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tllr.values = true := by
  decide +kernel
theorem c3453tll_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152095695292) c3453tlll c3453tllr (by decide +kernel) c3453tlll_closed c3453tllr_closed
theorem c3453tlrl_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tlrl.values = true := by
  decide +kernel
theorem c3453tlrr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tlrr.values = true := by
  decide +kernel
theorem c3453tlr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135989391493) c3453tlrl c3453tlrr (by decide +kernel) c3453tlrl_closed c3453tlrr_closed
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 48586936885) c3453tll c3453tlr (by decide +kernel) c3453tll_closed c3453tlr_closed
theorem c3453trll_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453trll.values = true := by
  decide +kernel
theorem c3453trlr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453trlr.values = true := by
  decide +kernel
theorem c3453trl_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 195661934442) c3453trll c3453trlr (by decide +kernel) c3453trll_closed c3453trlr_closed
theorem c3453trrl_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453trrl.values = true := by
  decide +kernel
theorem c3453trrr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453trrr.values = true := by
  decide +kernel
theorem c3453trr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 113923155394) c3453trrl c3453trrr (by decide +kernel) c3453trrl_closed c3453trrr_closed
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152898936758) c3453trl c3453trr (by decide +kernel) c3453trl_closed c3453trr_closed
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 24381186) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 175588677
noncomputable def c3454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc334ccd03c700d00c0c3c3cf330d
noncomputable def c3454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0fff20cf8cc33ccbf3230cbc320ccbcf2
noncomputable def c3454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3454tl c3454tr
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454tl_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tl.values = true := by
  decide +kernel
theorem c3454tr_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tr.values = true := by
  decide +kernel
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3454tl c3454tr (by decide +kernel) c3454tl_closed c3454tr_closed
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 239588677
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf133340f100c0c3cf0f30f1
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcf8c03330f33ef0cb03e0cf8f3e
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 431588677
noncomputable def c3456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233343cd3f34f3c00c0c3c0cf00f1
noncomputable def c3456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c33e330cff2fcc8cf2f3cbff2
noncomputable def c3456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3456tl c3456tr
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456tl_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tl.values = true := by
  decide +kernel
theorem c3456tr_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tr.values = true := by
  decide +kernel
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3456tl c3456tr (by decide +kernel) c3456tl_closed c3456tr_closed
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 495588677
noncomputable def c3457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30cf8cc3f3cbc32fccbff23f3430d3334f3c00c0c3c03c4032
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  decide +kernel
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 559588677
noncomputable def c3458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc3f0c833e03c403030f0ccd
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3458t⟩
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  decide +kernel
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 751588677
noncomputable def c3459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30cf8f3efcf8ccdf337c3c00c0c3c03c7c32
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3459t⟩
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  decide +kernel
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 815588677
noncomputable def c3460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c3460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c3460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3460tl c3460tr
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3460t⟩
theorem c3460tl_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460tl.values = true := by
  decide +kernel
theorem c3460tr_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460tr.values = true := by
  decide +kernel
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3460tl c3460tr (by decide +kernel) c3460tl_closed c3460tr_closed
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 879588677
noncomputable def c3461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff3e0cf8f3ef0cfccdf0c80f100c0c3c3337c3e
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3461t⟩
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  decide +kernel
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 1135588677
noncomputable def c3462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30cf8cf3f3c8332fccbff23f34ccd0f34f3c00c0c3c03c7c32
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3462t⟩
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  decide +kernel
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 127588677
noncomputable def c3463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd0cf0f3c00c003c30f00f1
noncomputable def c3463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cff2ffc833efcc8cf2f0c83323ccbcf2
noncomputable def c3463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3463tl c3463tr
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3463t⟩
theorem c3463tl_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tl.values = true := by
  decide +kernel
theorem c3463tr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tr.values = true := by
  decide +kernel
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3463tl c3463tr (by decide +kernel) c3463tl_closed c3463tr_closed
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 191588677
noncomputable def c3464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ffc833efcc8032f0cbcf2333400d0c34f3c00c0c3c03c4fcd
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3464t⟩
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  decide +kernel
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 255588677
noncomputable def c3465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030fff2fccbcf200f8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3465t⟩
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  decide +kernel
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 447588677
noncomputable def c3466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030fcf2f0cbf32ffc80f13334c3c00c03303cf0fcd
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3466t⟩
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  decide +kernel
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 511588677
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333433103c4c3c00c0cf03fc0f3c
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fff20cfbf323f37c320ccbcf2
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 575588677
noncomputable def c3468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030fcf20ccbf32ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3468t⟩
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  decide +kernel
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 639588677
noncomputable def c3469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c30cfbcf2ffc8003f0c8ccd3f34f3c00c0c3c03c7f32
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3469t⟩
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  decide +kernel
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 767588677
noncomputable def c3470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80f3fccbcf2ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  decide +kernel
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 831588677
noncomputable def c3471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300f833ef3cbc32fccbff23334c0d3c34f3c00c0c3c03c4fcd
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3471t⟩
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  decide +kernel
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 1279588677
noncomputable def c3472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcfff2fccbcf20cf8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3472t⟩
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  decide +kernel
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 1285996677
noncomputable def c3473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4cfcf3f00f1c3c0c3c00c303003c3c3c
noncomputable def c3473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0e0c3cf0f3337ccd0fc4ff1ffc7c32
noncomputable def c3473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3473tl c3473tr
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3473t⟩
theorem c3473tl_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473tl.values = true := by
  decide +kernel
theorem c3473tr_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473tr.values = true := by
  decide +kernel
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3473tl c3473tr (by decide +kernel) c3473tl_closed c3473tr_closed
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 1292396677
noncomputable def c3474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7cfc03c4cf130f3c3c00c00f0c3c0cfc
noncomputable def c3474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0e0c3cf0ff3370323fc7ff13337c32
noncomputable def c3474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3474tl c3474tr
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3474t⟩
theorem c3474tl_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tl.values = true := by
  decide +kernel
theorem c3474tr_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tr.values = true := by
  decide +kernel
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3474tl c3474tr (by decide +kernel) c3474tl_closed c3474tr_closed
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 1301996677
noncomputable def c3475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cccdf0cbc0e33f00f100c00f030f03f1
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3475t⟩
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  decide +kernel
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 1305196677
noncomputable def c3476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f3337c32f0380f10fc4c3c00c00f033f0c0d
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3476t⟩
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476t.values = true := by
  decide +kernel
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 1308396677
noncomputable def c3477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e0c3c00e00cbc3230380f10fc4c3c00c00f033f0ccd
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3477t⟩
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  decide +kernel
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 1311596677
noncomputable def c3478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4cfcf3f00f1c3c0c3c00c303003c3c3c
noncomputable def c3478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff337c323fc7ff13337c0e
noncomputable def c3478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3478tl c3478tr
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3478t⟩
theorem c3478tl_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tl.values = true := by
  decide +kernel
theorem c3478tr_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tr.values = true := by
  decide +kernel
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3478tl c3478tr (by decide +kernel) c3478tl_closed c3478tr_closed
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 1317996677
noncomputable def c3479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f3cfc03c70f000c3c3003c0c3c
noncomputable def c3479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fc32ffc4ccdf337c3e
noncomputable def c3479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3479tl c3479tr
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3479t⟩
theorem c3479tl_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tl.values = true := by
  decide +kernel
theorem c3479tr_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tr.values = true := by
  decide +kernel
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3479tl c3479tr (by decide +kernel) c3479tl_closed c3479tr_closed
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 1321196677
noncomputable def c3480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c70f000c3c3003c0c3c
noncomputable def c3480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3fccd3fc7ff13337c32
noncomputable def c3480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3480tl c3480tr
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3480t⟩
theorem c3480tl_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tl.values = true := by
  decide +kernel
theorem c3480tr_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tr.values = true := by
  decide +kernel
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3480tl c3480tr (by decide +kernel) c3480tl_closed c3480tr_closed
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 1324396677
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7cfc03c4c3c00c00f0c3c0cfc
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fc32ffc4ccdf337c3e
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 1333996677
noncomputable def c3482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cccdf0cbc3e33f00f100c00f030f03f1
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3482t⟩
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  decide +kernel
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 1337196677
noncomputable def c3483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cccdf0cbc3e33f00f100c00f030f03f1
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  decide +kernel
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 1340396677
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff00f10fc4c3c00c00f00fc0cfc
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cffefffbcfe0fcbc3e33f83fe
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 2562796677
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c830f03c403030f0ccd
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 3845996677
noncomputable def c3486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1f0f0cfc00c303030f3cfc
noncomputable def c3486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0e0c3cf0ff0c80f2ffc4ccdf3370f2
noncomputable def c3486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3486tl c3486tr
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3486t⟩
theorem c3486tl_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486tl.values = true := by
  decide +kernel
theorem c3486tr_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486tr.values = true := by
  decide +kernel
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3486tl c3486tr (by decide +kernel) c3486tl_closed c3486tr_closed
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 3852396677
noncomputable def c3487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c3487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0e0c3cf0ff0c80f23337ccdc0cb0f2
noncomputable def c3487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3487tl c3487tr
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3487t⟩
theorem c3487tl_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tl.values = true := by
  decide +kernel
theorem c3487tr_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tr.values = true := by
  decide +kernel
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3487tl c3487tr (by decide +kernel) c3487tl_closed c3487tr_closed
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 3861996677
noncomputable def c3488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3203cbc0e03c43f100c0c3c33f0ccd
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3488t⟩
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  decide +kernel
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 3865196677
noncomputable def c3489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c0f200cbc32f0383f13034cfc00c0c3c03c4ccd
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3489t⟩
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  decide +kernel
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 3868396677
noncomputable def c3490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e0c3c00ef0c80f230383f13334cfc00c0c3c03c4032
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3490t⟩
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  decide +kernel
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 3871596677
noncomputable def c3491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c3491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f03cb0f2f337032f0cbc0e
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3491t⟩
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  decide +kernel
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 3877996677
noncomputable def c3492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc4cfc00c3c3030f3cfc
noncomputable def c3492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3f0f2f337c3203cbc3e
noncomputable def c3492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3492tl c3492tr
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3492t⟩
theorem c3492tl_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tl.values = true := by
  decide +kernel
theorem c3492tr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tr.values = true := by
  decide +kernel
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3492tl c3492tr (by decide +kernel) c3492tl_closed c3492tr_closed
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 3881196677
noncomputable def c3493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c40f10fc4cfc00c3c3030f3cfc
noncomputable def c3493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3c0f23337ccdf0cb0f2
noncomputable def c3493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3493tl c3493tr
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3493t⟩
theorem c3493tl_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tl.values = true := by
  decide +kernel
theorem c3493tr_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tr.values = true := by
  decide +kernel
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3493tl c3493tr (by decide +kernel) c3493tl_closed c3493tr_closed
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 3884396677
noncomputable def c3494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc7cfc00c0c3c33f00f1
noncomputable def c3494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3f0f2f337c3203cbc3e
noncomputable def c3494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3494tl c3494tr
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3494t⟩
theorem c3494tl_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tl.values = true := by
  decide +kernel
theorem c3494tr_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tr.values = true := by
  decide +kernel
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3494tl c3494tr (by decide +kernel) c3494tl_closed c3494tr_closed
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 3893996677
noncomputable def c3495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3203cbc3e03c43f100c0c3c33f0ccd
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3495t⟩
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  decide +kernel
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 3897196677
noncomputable def c3496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3203cbc3e03c43f100c0c3c33f0ccd
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3496t⟩
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  decide +kernel
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
