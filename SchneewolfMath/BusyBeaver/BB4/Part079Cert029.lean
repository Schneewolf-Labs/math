import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c2090M : Machine 4 := unpackMachine4 17045447527
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc8331f0cbffc0ff0ffc00c4cfcfcf00fcf0f00000f00c3c3cf3cfc
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fff0cc3f3cfff03ff3bc03fc3bcf2ffcbc0ef33bcc3
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 17051847527
noncomputable def c2091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc00f0c3c00000c00f03c3c
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200cbc32fcc80310ff0ffcfff0331
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2091tll c2091tlr
noncomputable def c2091trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcceff38c03f038f0effc800e303bf0e
noncomputable def c2091trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3ffc0fcc3ff0fc3f
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2091t⟩
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tll.values = true := by
  decide +kernel
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tlr.values = true := by
  decide +kernel
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091trl.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091trr.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 17055047527
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc8331f0cbffc0ff0ffc00c4cfcfcf00fcf0f00000f00c3c3cf3cfc
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fff0cc3f3cfff03ff3bc03fc3bcf2ffcbc0ef33bcc3
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 17061447527
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b8e5adbbc9ae35cb6ef26b8810dbbc9ae286b6ef26b8b5adbbc00019ae6a700798008aac00000000400000573510000008ae6a70079b6f9aac
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1717810d6dc5c5e86b5b71717a2b96d45c5f9ae5b51717b6f96d4000e0457330003df35ccc3cd686df310f35b5b7cc43cd796df31171780086d4
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660966259644) c2093tll c2093tlr
noncomputable def c2093trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79df3558a9ae20455f98000544538201e60001628079d73558a00000008a0400066a22815c5f96b5b71717d72d6dc5c5f7cb5b700000045382
noncomputable def c2093trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3cd6dbe635c003e6a29973cd68ae635cf35e6b98d79ae396ddf98f3580004039ae37cd5f9a6b8a1b77e69ae2d6ddf980038002997
noncomputable def c2093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660957902822) c2093trl c2093trr
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586912483036) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0xdbe735ca2b9cb6ed6dd0dbdf35ae6a0456f96d72dcb5ad6b50d6810d00119a880010000), (unpackWindows 5 3 5 0xf39ae279ac0038000), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660966259644) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093trl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trl.values = true := by
  decide +kernel
theorem c2093trr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trr.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660957902822) c2093trl c2093trr (by decide +kernel) c2093trl_closed c2093trr_closed
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586912483036) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 17067847527
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc8331f0cbffc0ff0ffc00c4cfcfcf00fcf0f00000f00c3c3cf3cfc
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fff0cc3f3cfff03fffbc03fcfbcf2ffcbc3ef3fbcc3
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 17071047527
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc8331f0cbffc0ff0ffc00c4cfcfcf00fcf0f00000f00c3c3cf3cfc
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fff0cc3f3cfff03fffbc03fcfbcf2ffcbc3ef3fbcc3
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 17077447527
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc8331f0cbffc0ff0ffc00c4cfcfcf00fcf0f00000f00c3c3cf3cfc
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fff0cc3f3cfff03fffbc03fcfbcf2ffcbc3ef3fbcc3
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 17083847527
noncomputable def c2097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f3c3c00003c030f0f3c
noncomputable def c2097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fcc80f2f3c83313ff3ffc00c7c32
noncomputable def c2097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2097tll c2097tlr
noncomputable def c2097trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033ffbffef00fcfef0fbf3e33f83fe
noncomputable def c2097trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fff0cc3ff0fff3f
noncomputable def c2097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2097trl c2097trr
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2097t⟩
theorem c2097tll_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tll.values = true := by
  decide +kernel
theorem c2097tlr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tlr.values = true := by
  decide +kernel
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2097tll c2097tlr (by decide +kernel) c2097tll_closed c2097tlr_closed
theorem c2097trl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097trl.values = true := by
  decide +kernel
theorem c2097trr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097trr.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2097trl c2097trr (by decide +kernel) c2097trl_closed c2097trr_closed
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 17087047527
noncomputable def c2098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f3c3c00003c030f0f3c
noncomputable def c2098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc32fcc80310ff0ffcfff0331
noncomputable def c2098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2098tll c2098tlr
noncomputable def c2098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0fcfeffcbc3efcfbffe
noncomputable def c2098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2098trl c2098trr
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2098t⟩
theorem c2098tll_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tll.values = true := by
  decide +kernel
theorem c2098tlr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tlr.values = true := by
  decide +kernel
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2098tll c2098tlr (by decide +kernel) c2098tll_closed c2098tlr_closed
theorem c2098trl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trl.values = true := by
  decide +kernel
theorem c2098trr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trr.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2098trl c2098trr (by decide +kernel) c2098trl_closed c2098trr_closed
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 17026263547
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd003700d03340310000c3cf0f3031
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3cbc0330ff0f2f337c3203c8cf2
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 17026279547
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd3337ccd00c70310000c3cf0f00cd
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30ffcf203cb0f233cbc03
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 17026303547
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c37f3c00c7c3c0000c3c3cf0331
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fc0f2f3cbc323337ccdfccbc03
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 17026319547
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc80cd3337ccd3cf3f3c0000c3cf0f0031
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0c0ff0333cbcf2f00fcc3
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 17026335547
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330ffcfdf0c80f200c40fd0000c3cf0f0cfd
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 17026359547
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c80f2f00c0fd33f7c3c0000c3c00c7cfd
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 17045447567
noncomputable def c2105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203cbf3c00c7c32f0f033c000030030f0f3c
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff00ff030338ccef33bcc3
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2105t⟩
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tl.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 17055047567
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc32fcc80f23cf3f3c0000c3cf0f0031
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0c0ff03333bccef00fcc3
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 17077447567
noncomputable def c2107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfcf0cfcf3f3c3c00003c030f0f3c
noncomputable def c2107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff203cbcf20fcbc32fff00310cc7f32
noncomputable def c2107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2107tll c2107tlr
noncomputable def c2107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033ffbffef00fcfefcf80fe33f83fe
noncomputable def c2107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fff0cc3ff0fff3f
noncomputable def c2107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2107trl c2107trr
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2107t⟩
theorem c2107tll_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tll.values = true := by
  decide +kernel
theorem c2107tlr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tlr.values = true := by
  decide +kernel
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2107tll c2107tlr (by decide +kernel) c2107tll_closed c2107tlr_closed
theorem c2107trl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107trl.values = true := by
  decide +kernel
theorem c2107trr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107trr.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2107trl c2107trr (by decide +kernel) c2107trl_closed c2107trr_closed
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 17087047567
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fbf3e03fbff203cbcf2f0fbc32fcf0031f0f00000c00c3c3cf3f32
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3cfff3ff3fcc3f0f0ffc3fc0cffefffbc03f30fc3f
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 17029447587
noncomputable def c2109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf303c30f3c3ccc030c000030000c0003c
noncomputable def c2109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323cc7f31f0c8c313cf3f3c00c7c31
noncomputable def c2109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2109tll c2109tlr
noncomputable def c2109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cccef33bc033c3bf0ef3c8c0ef0380ce
noncomputable def c2109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33ffc3f330fcc330fcf3f
noncomputable def c2109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2109trl c2109trr
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2109t⟩
theorem c2109tll_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tll.values = true := by
  decide +kernel
theorem c2109tlr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tlr.values = true := by
  decide +kernel
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2109tll c2109tlr (by decide +kernel) c2109tll_closed c2109tlr_closed
theorem c2109trl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109trl.values = true := by
  decide +kernel
theorem c2109trr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109trr.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2109trl c2109trr (by decide +kernel) c2109trl_closed c2109trr_closed
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 17032647587
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc3203c80310000c3cf0f3031
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f303bc0ef00fc3f
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 17035847587
noncomputable def c2111tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3cfc0f0cc3cf30f3c03c000000300300f0f03c
noncomputable def c2111tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc313ccf3f33c000c4333c00cf0c33cf0cf3333c
noncomputable def c2111tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261180) c2111tlll c2111tllr
noncomputable def c2111tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2f0cc8f332fccc8fc323c0cbf032f30cbfc32
noncomputable def c2111tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e3f3cbfcf23c038ccf2f03c8f0f2fc3cbccf2
noncomputable def c2111tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2111tlrl c2111tlrr
noncomputable def c2111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2111tll c2111tlr
noncomputable def c2111trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc03cc00ff003cf00cf30eff038330eccc3bf30e
noncomputable def c2111trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc30330c3cc3cf30cf0c3fcc0c30c3cc30ff0c3
noncomputable def c2111trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c2111trll c2111trlr
noncomputable def c2111trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffff0ff333ffccfc3c3f0c0ff303ffc0ff3c3f
noncomputable def c2111trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff0f3ff3cff3f3fcccff3c3fff0ff033ffccff
noncomputable def c2111trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209151) c2111trrl c2111trrr
noncomputable def c2111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261315) c2111trl c2111trr
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c2111t⟩
theorem c2111tlll_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tlll.values = true := by
  decide +kernel
theorem c2111tllr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tllr.values = true := by
  decide +kernel
theorem c2111tll_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261180) c2111tlll c2111tllr (by decide +kernel) c2111tlll_closed c2111tllr_closed
theorem c2111tlrl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tlrl.values = true := by
  decide +kernel
theorem c2111tlrr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tlrr.values = true := by
  decide +kernel
theorem c2111tlr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2111tlrl c2111tlrr (by decide +kernel) c2111tlrl_closed c2111tlrr_closed
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2111tll c2111tlr (by decide +kernel) c2111tll_closed c2111tlr_closed
theorem c2111trll_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trll.values = true := by
  decide +kernel
theorem c2111trlr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trlr.values = true := by
  decide +kernel
theorem c2111trl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c2111trll c2111trlr (by decide +kernel) c2111trll_closed c2111trlr_closed
theorem c2111trrl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trrl.values = true := by
  decide +kernel
theorem c2111trrr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trrr.values = true := by
  decide +kernel
theorem c2111trr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209151) c2111trrl c2111trrr (by decide +kernel) c2111trrl_closed c2111trrr_closed
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261315) c2111trl c2111trr (by decide +kernel) c2111trl_closed c2111trr_closed
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 17045447587
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2303bf3200c7c3203cbc3c3cf003c000030030f3f3c
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fff3ff0fcf3f03fc0c3f30fc033c3bf0efc0cc3f
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 17051847587
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ef3c800efcc8032f0c80f2fcf3c3c3cf003c000030030f0031
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff3cfcc3ff0fff3f030cf03fc0cc033c3bf0ef00fcc3
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 17055047587
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff00c03ff0fcc0ef0c80f200c400030f3c3c30cbc0e
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 17067847587
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff0fbc0303ffc3203cbc3c0000c3c00c4c3e
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 17071047587
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff0fbc0303ffc3203cbc3c0000c3c00c4c3e
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 17077447587
noncomputable def c2117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfcf0f0f3c000030030f3f3c
noncomputable def c2117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbf32fff0031f0c80f2
noncomputable def c2117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2117tll c2117tlr
noncomputable def c2117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ff03f30c3c33ffbffefcf8cfef3fbc03
noncomputable def c2117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c2117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2117trl c2117trr
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2117t⟩
theorem c2117tll_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tll.values = true := by
  decide +kernel
theorem c2117tlr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tlr.values = true := by
  decide +kernel
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2117tll c2117tlr (by decide +kernel) c2117tll_closed c2117tlr_closed
theorem c2117trl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trl.values = true := by
  decide +kernel
theorem c2117trr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trr.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2117trl c2117trr (by decide +kernel) c2117trl_closed c2117trr_closed
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 17083847587
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230fbc3e00c7c320000c3cf0f00f2
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33ffcfffffbc03f3f83fe3ff8c3f
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 17087047587
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff0fbc0303ffc3203cbc3c0000c3c00c4c3e
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 17090295247
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33cbc3203cbcf23034031c0c4c0c000000cf033c0d
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 17090295267
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0030c0fc00f2300c8f032cc00c000d30034300c000003000000c4f00d
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 17090295327
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330ffc0df0c80f2f030031000000c3030c0d
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 17090295347
noncomputable def c2123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3ff037c3203c80310034c0c000000cf030c0d
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  decide +kernel
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 17090295387
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f000fc3203cbc03f0340313034c0c000000cf030c32
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 17090295427
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3ff0c8c0df0340f200c4c3cf0f3c000000c0000f000d
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 17090295467
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f30cbc3203c80313034c3c000003cf0f3c0d
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 17090295487
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330fc0f2f037c32300c0310034c3c000003cf0f0c0d
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 17090295547
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334f00d3f034f30d0f0f000310000003000c0f00c31
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ffcc0ff0c30c0fff0033f0c8f332003cbfc03
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 17090303207
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0c80f2f00cc0d00000310037c0d
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 17090319207
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0f2f00c03ff034c3200000313037c32
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 17090375227
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313333ccc00c40cc000000cc0330cc
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3cbc0330ff0f2f0f7c3203c8cf2
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 17090375247
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433dc0f433100f4c3df3300cc3330cc000000c0f300031
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fc0f2f3cbc323cf7f3dfccbc03
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 17090375287
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03130f7c3d3333ccc00000ccc330031
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30ffcf203cb0f233cbc03
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 17090375327
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130f4cccfc300ccf333c0c0c3000c00003003030f0c
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fc0f2f3cbc323cf7f3dfccbc03
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 17090375347
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf433130f7c3d3333ccc00000c00330031
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcc330ffc3ff3cbc03f0cbf3203cbf03
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 17090375387
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fccbc3d3cf7f3df33003100000cc3330c3d
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0c0ff0333cbcf2f00fcc3
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 17090375427
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3ff0c8c3df0f40f2f3f00fc33f0c3c0003c00f0f0031
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 17090375447
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330ffc3df0c80f2f3f003100000fc33f0c3d
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 17090375487
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c80f2f00c03130f4cfc00000fcf3f3c3d
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 17125599207
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef00c0ff03cbc3df0c80310003c0030f4c3e
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 17173447227
noncomputable def c2141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cc30000c303330000030000c000c0
noncomputable def c2141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4c313c33f0c00c7c31
noncomputable def c2141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2141tll c2141tlr
noncomputable def c2141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f0efc38c0efcc80f2f3cbc0e
noncomputable def c2141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc3f33bc03fc0cc3f
noncomputable def c2141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2141trl c2141trr
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2141t⟩
theorem c2141tll_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tll.values = true := by
  decide +kernel
theorem c2141tlr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tlr.values = true := by
  decide +kernel
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2141tll c2141tlr (by decide +kernel) c2141tll_closed c2141tlr_closed
theorem c2141trl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141trl.values = true := by
  decide +kernel
theorem c2141trr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141trr.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2141trl c2141trr (by decide +kernel) c2141trl_closed c2141trr_closed
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 17173447247
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f3038cf2f3cbc0ef0c8031c0c4c0c000000cf0300f2
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 17173447287
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230cbc0c000000c3030031
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc03f00c0030038c0ef03b003
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 17173447327
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc0f2303bc0ef030031000000c3033c32
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 17173447367
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3ff03800e3038c03f0c803100c8c0c000000cf0300f2
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 17173447387
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c8c32f0cbc0c000000c3030031
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc03303bc0e000fc03
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 17173447447
noncomputable def c2147tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f3cfcf003130f3c3c000030000f033c
noncomputable def c2147tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc32fcc80f2f3c4ff13cc7f3133c7ff1
noncomputable def c2147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2147tll c2147tlr
noncomputable def c2147trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3bcce0f38fcefc380ce303bc0e3c38cce
noncomputable def c2147trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3ffc0fcc3ff0fc3f
noncomputable def c2147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2147trl c2147trr
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2147t⟩
theorem c2147tll_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tll.values = true := by
  decide +kernel
theorem c2147tlr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tlr.values = true := by
  decide +kernel
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2147tll c2147tlr (by decide +kernel) c2147tll_closed c2147tlr_closed
theorem c2147trl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147trl.values = true := by
  decide +kernel
theorem c2147trr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147trr.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2147trl c2147trr (by decide +kernel) c2147trl_closed c2147trr_closed
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 17173447467
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f03c8c0ef03803130c8c3c000003cf0f3c32
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 17173447487
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330ffc0e0038c0e300c031f0c8c3c000003cf0f00f2
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 17173447527
noncomputable def c2150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f0f3cfcf003c00000c00f00c3c
noncomputable def c2150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8331f0cbffcf3f03fc3ff0031
noncomputable def c2150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2150tll c2150tlr
noncomputable def c2150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03fc3bcceff3bc0ef3cbff23038f0e
noncomputable def c2150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff30ffc330fcf3f
noncomputable def c2150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2150trl c2150trr
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150tll_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tll.values = true := by
  decide +kernel
theorem c2150tlr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tlr.values = true := by
  decide +kernel
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2150tll c2150tlr (by decide +kernel) c2150tll_closed c2150tlr_closed
theorem c2150trl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150trl.values = true := by
  decide +kernel
theorem c2150trr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150trr.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2150trl c2150trr (by decide +kernel) c2150trl_closed c2150trr_closed
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 17173447567
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2f3cbc32fcf0031fccbc3c0cf003c000030030f0f3c
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fcccef33bf0ef038f0e033bc03
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 17173447587
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e0c3bcf2fcc80f23038031f0c8c3c000003cf0f0332
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fff3ff0fcf3f03fccc3f30ff03fc3bc03030cc3f
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 17189503207
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f03c8c3ef0f8c0df0340310003c000037c32
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 17189599207
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef00c0ff03cbc3df0c80310003c0030f4c3e
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 17205447227
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313333ccc00c40cc000000cc0330cc
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0fbc0330ffcf203cb0f233c8c3e
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 17205447287
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb03130cbc323333ccc00000ccc330031
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30ffc3e33cbcf230fbc03
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 17205447327
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31f0c8cccfc300ccf333c0c0c3000c00003003030f0c
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fcf3efcf8c3e03cbcf2f0fbc03
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 17205447367
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf2f0c8332fccbccc00c40cc00000c03330331
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30cc3ff0ffc03fc0cf3ef0f833efcf8cc3
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 17205447387
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c803e03cbc32fcc8cf20cc7ccc00c40cc00000c03330032
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcc330fc33f3c0fc030c0ff3ef0f8f3e300ff03
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 17205447467
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc0f230fbc3ef3f003100000fc33f3c32
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 17205447487
noncomputable def c2161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00c031f0c8cfc00000fcf3f00f2
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  decide +kernel
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 17205447527
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff203cbcf2f0c80310cc7f323ff3cfc0ff00fc00003c033f3ffc
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fffc330fcf3ffc0fffef00ff3ef0f8f3ef3fbcc3
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 17205447567
noncomputable def c2163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c003f3cfc
noncomputable def c2163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbcf2f0cbf3203c83f2
noncomputable def c2163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2163tll c2163tlr
noncomputable def c2163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cffefcfbcfe0ffbffe
noncomputable def c2163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2163trl c2163trr
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163tll_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tll.values = true := by
  decide +kernel
theorem c2163tlr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tlr.values = true := by
  decide +kernel
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2163tll c2163tlr (by decide +kernel) c2163tll_closed c2163tlr_closed
theorem c2163trl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163trl.values = true := by
  decide +kernel
theorem c2163trr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163trr.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2163trl c2163trr (by decide +kernel) c2163trl_closed c2163trr_closed
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 17205447587
noncomputable def c2164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00000c003f03fc
noncomputable def c2164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cfbcf20ccbf3203cbff2
noncomputable def c2164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2164tll c2164tlr
noncomputable def c2164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0ccc3f30fffe33fbcfe3ffbc03
noncomputable def c2164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffcf3fff0cc3ff0fff3f
noncomputable def c2164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c2164trl c2164trr
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164tll_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tll.values = true := by
  decide +kernel
theorem c2164tlr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tlr.values = true := by
  decide +kernel
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2164tll c2164tlr (by decide +kernel) c2164tll_closed c2164tlr_closed
theorem c2164trl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164trl.values = true := by
  decide +kernel
theorem c2164trr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164trr.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c2164trl c2164trr (by decide +kernel) c2164trl_closed c2164trr_closed
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 17368655207
noncomputable def c2165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc40cc033303ccc000300c0c000003c000fc003c0c0
noncomputable def c2165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc37f00d00c34330d3ccc7f331fc0c403310ccc4f00d
noncomputable def c2165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2165tll c2165tlr
noncomputable def c2165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c338fcf2ff3c830ce3c3cbf0f23c0cbf032003c80cf2
noncomputable def c2165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0c0fff03f0ccfffcce033383cce3f33bf033
noncomputable def c2165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2165trl c2165trr
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2165t⟩
theorem c2165tll_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tll.values = true := by
  decide +kernel
theorem c2165tlr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tlr.values = true := by
  decide +kernel
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2165tll c2165tlr (by decide +kernel) c2165tll_closed c2165tlr_closed
theorem c2165trl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165trl.values = true := by
  decide +kernel
theorem c2165trr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165trr.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2165trl c2165trr (by decide +kernel) c2165trl_closed c2165trr_closed
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 17375055207
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c830f2fc034f032fc0c8f031fc0c7f00000003c000000c4f00d
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ffc0fc033f0ccfff0330c0fcf0cefc3c830cefc338f03f
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 17403855207
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc8c0df037c3200c4c310003000f003c31
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc3330fccff0ff8ffe03f8cfef3fbffe
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 17407055207
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032fc0c4f00dfc034003100003c000fc000f031
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00ffc33ff3cffff0330c3f8f0fefc3f8303f
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 17346295247
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fccf2f0c80f2f3c8c0d00c70313030000f00000cf033c0d
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 17346295267
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034031c0c4c0dc030c0c0003c000033c0c
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc33f0ccc3fc3c8cf2c0cbc3203cbcf2
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 17346295287
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100034300c3c033f00c3c003f000000003000cc000000c
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0330c0fc0033300cfc033fc034f032f0034300d3c03400f2
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 17346295327
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3ff037c3203cbc0c00c400c0003c003030c0d
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 17346295347
noncomputable def c2173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ffc323037c0d03cbc0c00c400c0003c00303000d
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  decide +kernel
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 17346295387
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df030031003400c0000c00f000c0c
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc03330cbc3203cbc33
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 17346295427
noncomputable def c2175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc3ff0c8c0df0340f200c4c3cf0f3c000000c0000f000d
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  decide +kernel
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 17346295467
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ffc32f034c3203cbc3c00c403c0003c0030f0c0d
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 17346295487
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330fc0f2f037c3230cfc3c00c403c0003c0030f0c0d
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 17346303207
noncomputable def c2178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3203cbc330034c0d0003c0000c7c0d
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  decide +kernel
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 17368711207
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f30cfc3330380f2003bc0e00c8c0df0340310003c000037c32
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 17400711207
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e080038a4fa35000efa468d4003c691a350000fa3ca04000468f28100000000401ab4800010000000008a04ed58002925
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf1a3da5ced58000483000e0009a5c003be8f69701da0149eb8076c9f48be01da000162800049f479e000148d1e78076d2348be
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85873538) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x291a49f400a51a45f48c68f7d1e293c0010000), (unpackWindows 4 3 5 0x1da76ac0038000), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85873538) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 17403911207
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f20fc803e3037c0d0003c0000c7c32
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc3330fccff0ff8ffe03f8cfef3fbffe
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 17407111207
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fc30ff3c3fc303ffc0fbf033003fc303e3c0c800f23c0340000fc0000031fc034f03e
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 17368743207
noncomputable def c2183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc7f0f10cfc4f3f1fc0c40f3100003f000000c4f0f1
noncomputable def c2183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf7f33d03cf43f3dfc0f4333d3ffc7fff13c0f4f33d
noncomputable def c2183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2183tll c2183tlr
noncomputable def c2183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf38f0cefc33833ce3cfc8fff23c0c800f2033cbf00e
noncomputable def c2183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc3f3ffc3fff3fffff3bf03303f383fce3ff38303f
noncomputable def c2183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2183trl c2183trr
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2183t⟩
theorem c2183tll_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tll.values = true := by
  decide +kernel
theorem c2183tlr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tlr.values = true := by
  decide +kernel
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2183tll c2183tlr (by decide +kernel) c2183tll_closed c2183tlr_closed
theorem c2183trl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183trl.values = true := by
  decide +kernel
theorem c2183trr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183trr.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2183trl c2183trr (by decide +kernel) c2183trl_closed c2183trr_closed
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 17371943207
noncomputable def c2184tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b72000162407bc24ba4001eeb84a9a0000000228101ee05ae90007bad6ba4000000000401ed4800010001ee002e90007bc96ba40
noncomputable def c2184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c974cdd01f2b8497440038174cdd000eb5d337407cc96b5d101f2002d74407c816b5d101f2b5ad74407cc24b5d1
noncomputable def c2184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028242025637) c2184tll c2184tlr
noncomputable def c2184trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bda002e198000425a91e01de05c24d8003ae12d3e01de0001a280002d7091e00000114e080002e1238200012d48e08000497091e
noncomputable def c2184trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c25abcb000e05c2f2c003ad70bcb000f25c2f2cef68000483000eb5ae198003c96b866000f092e1980038002797
noncomputable def c2184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 941013094) c2184trl c2184trr
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009077469) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x84b4b84a4b82d7002e1092e4b5ad6b02d6002c0010000), (unpackWindows 4 3 5 0x1de77b40038000), c2184t⟩
theorem c2184tll_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tll.values = true := by
  decide +kernel
theorem c2184tlr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tlr.values = true := by
  decide +kernel
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028242025637) c2184tll c2184tlr (by decide +kernel) c2184tll_closed c2184tlr_closed
theorem c2184trl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trl.values = true := by
  decide +kernel
theorem c2184trr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trr.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 941013094) c2184trl c2184trr (by decide +kernel) c2184trl_closed c2184trr_closed
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009077469) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 17375143207
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0f7c3203cbc310003c0000c4c3d
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f333bccef0cfc3f
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 17400743207
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c310003c0000c4c3d
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcfef0cc0f23ff7ffdf0c8cfe
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 17403943207
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f7c3203cbc310003c0000c4c3d
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0ccc3f33fcffe33fbcfe0ffbffe
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 17407143207
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3f8c3ff0c8c3df0f40310003c00f0c40f2
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 17346375227
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf330031c0300cc0003c0000330cc
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3cbc3330ff0f2f0f7c3203c8cf2
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 17346375247
noncomputable def c2190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3303cc03f303fcc03c303f0c000003f0000c3000cc0
noncomputable def c2190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d000c40331300f4fcccfc3300ccc0f333fccc
noncomputable def c2190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c2190tll c2190tlr
noncomputable def c2190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cbf33d3c0cbf032f0cf4333dfc0f4033d30cf4f33d
noncomputable def c2190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0c0fff03f0ccfffcf2fc3c80cf23f3cbf033
noncomputable def c2190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2190trl c2190trr
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2190t⟩
theorem c2190tll_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tll.values = true := by
  decide +kernel
theorem c2190tlr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tlr.values = true := by
  decide +kernel
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c2190tll c2190tlr (by decide +kernel) c2190tll_closed c2190tlr_closed
theorem c2190trl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190trl.values = true := by
  decide +kernel
theorem c2190trr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190trr.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2190trl c2190trr (by decide +kernel) c2190trl_closed c2190trr_closed
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 17346375287
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc330ccc0003c000333ccc
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f33cbcf2f0c80f2c3cbc33
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 17346375327
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x313333cccfc3030c3c300cc3033cc000303000003c00fc03c0c
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fff33f3cfc3ff3cbf3203cbf3df0f4f3df0cbc33
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 17346375347
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4cccf330331fc33cc0f033f000003c0003000cc
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffccfcf3f0fc0f2f3cbc323cf7f3dfccbc33
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 17346375387
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f40313333ccc0cc7f0cf303c0c0300000f003f0033000cc
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fff33f3cfc3ff0cccf2f3cbf32fcf7c3203c8333
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 17346375427
noncomputable def c2195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc3ff0c8c3df0f40f2f3f00fc33f0c3c0003c00f0f0031
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2195t⟩
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  decide +kernel
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 17346375447
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3ff0f7c3203cbcfc00c40fc0003c0033f0c3d
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 17346375487
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0f2f0f7c32f0cfcfc00c40fc0003c0033f0c3d
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 17352783207
noncomputable def c2198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc7cf10fc70310003c0000c4cf1
noncomputable def c2198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdc0f4c3df0f70fd
noncomputable def c2198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2198tll c2198tlr
noncomputable def c2198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bcf20fc80f23ff7ffdf0c8cf2
noncomputable def c2198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3f33ffc330f38fceff38c3f
noncomputable def c2198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2198trl c2198trr
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2198t⟩
theorem c2198tll_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tll.values = true := by
  decide +kernel
theorem c2198tlr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tlr.values = true := by
  decide +kernel
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2198tll c2198tlr (by decide +kernel) c2198tll_closed c2198tlr_closed
theorem c2198trl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198trl.values = true := by
  decide +kernel
theorem c2198trr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198trr.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2198trl c2198trr (by decide +kernel) c2198trl_closed c2198trr_closed
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 17355983207
noncomputable def c2199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c2199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c8032c0cbc32cff4ffd33f7cfd0ff7ffd
noncomputable def c2199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2199tll c2199tlr
noncomputable def c2199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef33b00ef0380ce3fcbff2f3c83f2cfc800e
noncomputable def c2199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc33cf38fceff38c3f
noncomputable def c2199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2199trl c2199trr
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2199t⟩
theorem c2199tll_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tll.values = true := by
  decide +kernel
theorem c2199tlr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tlr.values = true := by
  decide +kernel
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2199tll c2199tlr (by decide +kernel) c2199tll_closed c2199tlr_closed
theorem c2199trl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199trl.values = true := by
  decide +kernel
theorem c2199trr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199trr.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2199trl c2199trr (by decide +kernel) c2199trl_closed c2199trr_closed
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 17359183207
noncomputable def c2200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c2200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203cbffdcff4ffd30c8cfdf3f40fd30f7c3dc3f43fd
noncomputable def c2200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2200tll c2200tlr
noncomputable def c2200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce3f3bccef038cce0f38ff2ffc83f233cbcf2cfc8c0e
noncomputable def c2200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ff03fc0cfc3330ff0ff
noncomputable def c2200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2200trl c2200trr
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2200t⟩
theorem c2200tll_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tll.values = true := by
  decide +kernel
theorem c2200tlr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tlr.values = true := by
  decide +kernel
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2200tll c2200tlr (by decide +kernel) c2200tll_closed c2200tlr_closed
theorem c2200trl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200trl.values = true := by
  decide +kernel
theorem c2200trr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200trr.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2200trl c2200trr (by decide +kernel) c2200trl_closed c2200trr_closed
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 17368783207
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cff403fd0cff7f0fd0c3f4f0fd033f4333d3c0f7f03d00fc40000fc000003103fc43f3d
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c0fc33ff3ff38fcce3cf3bf03303fc8f032003c8fffd03ff43ffdffff4f0ce
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 17371983207
noncomputable def c2202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11dc4a04000000228100014cc4a0407bd32ea7000000000401ab4800010001ee2cba9c007bc76ea70
noncomputable def c2202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19894e08003edd4cdd00000114e080038b31db5000198ee274ed58002ca501da01662b4003e5d4cdd
noncomputable def c2202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61446301) c2202tll c2202tlr
noncomputable def c2202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1da0165d18003d32ee36000f1dbb8d80006ddc91e0000ee48e08076800058a000197724780038b2ee36
noncomputable def c2202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfb772f2c003c771697000f9772f2c0038b3169701db98edd18ed58000483000e0009a5c003d331697
noncomputable def c2202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31871047494) c2202trl c2202trr
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115495810) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1b7732ee663b753201676ea65d48ee34cc4598c76ea65c2cb80010000), (unpackWindows 4 3 5 0x1da76ac0038000), c2202t⟩
theorem c2202tll_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tll.values = true := by
  decide +kernel
theorem c2202tlr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tlr.values = true := by
  decide +kernel
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61446301) c2202tll c2202tlr (by decide +kernel) c2202tll_closed c2202tlr_closed
theorem c2202trl_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trl.values = true := by
  decide +kernel
theorem c2202trr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202trr.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31871047494) c2202trl c2202trr (by decide +kernel) c2202trl_closed c2202trr_closed
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 2) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115495810) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 17375183207
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80f23ff7cfd0ff7ffd03f4c3df0f40310003c000fc4cfd
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30fffcef0cfc0e0fcbff2f33bc3f
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 17384783207
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f43f130f40310003c00f0c7c3d
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef0ccc3ff0f8cfef0c80f20fcbcfe
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 17387983207
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc3330fccfff0fbcfef0c80f20fcbffe
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 17391183207
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef0cfc3e03c83f2f3f8c3f
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 17400783207
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc3330fccfff0fbcfef0c80f20fcbffe
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 17403983207
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffffbc3330ffcfe0ffbc3e03c83f233f8ffe
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 17407183207
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33ffcfff3fbffe03c83f2f0fbc33
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 17368791207
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f2003c8f0f23c0c8f33dfccf7f03200cf4f03dfc0f4003100003f00000cc4333d
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfff33f0c0fffccefc0cff03f0f33bf0ce0333830ce3f3cbfcf23c338fcce
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 17375191207
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3cbf032003c830f23c0f7f03d00003f000000c4f032
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33f0c0fcf03f3c33bf0cefc0cff03f
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 17400791207
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c32f3f43fd3ff4c3df0f40310003c000fc4cfd
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffffbc3330ffcfe0ff80fe0fcbc3e33f8ffe
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 17403991207
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c80f20fc8c3d0003c0000c7c3d
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0ccc3f33fcffe33fbcfe0ffbffe
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 17407191207
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffc303ffc3fbf03300ffc30fe3c0c800f23c0f40000fc0000031fc0f4f0fe
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 17352799207
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0f7c3203cb0310003c0000c4c3d
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f303bc0ef0cfc3f
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 17355999207
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb032f0c80f2c0c4c3d0003c0000c7c3d
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0ccc3f303bc0e30cfc3f
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 17371999207
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8032f0c8c3d0003c0000c7c3d
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc33303bc0e30ccc3f
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 17375199207
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c32f0c8c3d0003c0000c7c3d
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff03bc3300ffc3f
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 17381599207
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef0cc0ff03cbc3df0c80310003c0030f4c3e
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 17384799207
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc3df0cbc310003c0000c4c3d
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc33f0f8cfef3f8c3f
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
