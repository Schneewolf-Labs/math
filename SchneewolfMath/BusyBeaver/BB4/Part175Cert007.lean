import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c567M : Machine 4 := unpackMachine4 1187733397
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff00c30cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3e0cf8f3e3f340c20334ccd0f3403e
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 1188213397
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80330308ccd3f34c3e0c33cf0ffc033000c3c30fcc00f1
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1188373397
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c430c0cc7cf000c3c30fcc3ff0
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e3cf8cc23334fcd0308fc2
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1188533397
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f8f3e0c08fcd00080c203c7ff00c33f3000c3c30f3c0ccd
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1188693397
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33330f8fcd0308f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1189173397
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3e3cf8fcd3c34ccd03c80f1003030cf3c0030f0c3f30ffc0c0d
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1189333397
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e00cc0f23334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1190133397
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80330fc8fcd03c8c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 1190293397
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33cf80330fc8fcd03c8c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 1251253397
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33cf8fcd30f803303c7ff00c33f3000c3c30f3c0ccd
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 35253457
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ef3c4ccdf337f3c03c433c00c3c303cf0cf1
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 1315893477
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccd3308c3eccf00f100c3c300cf30f1
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 7715893477
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf0ffc033c0cc0f3000c0c30f0c3f30
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3f08c3e3334fcd3308f3e
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 14115893477
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2c33ad5000b7d6b54051d6b61404a700364e051ceb614052366a7d20002d403000000cc2c514240003000000000c0051c0003006890000c00002130b14
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x403140401400cc1d51d7d696d1d959a9fb8000003140529d9659a8ba765966a129c3659a82d47e88dd0b531a2374ba70d966a147433a5b4
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 127040467304) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x50001c38016d4070e8d20d9aa76349966a9d96e659aa74b52a7d68d51da9fa254000eb502d2d4003389656800ce250005ad40b5474ec6895
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x2d45ad761e34833a7c78d266a9dfe5b99aa77f2d43ad761d48cec52a22d4000243dd96a7ee5a00bb6150c9d9400da3a523a9f4a8a56800090f
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 738251826) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 383274013) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x3b15ad3ad66ab61a9f6590d97d6b500ce003000), (unpackWindows 10 2 6 0x96e76552351d95a2d48d200b005000), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 127040467304) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 738251826) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 383274013) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 20515893477
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff3f08c3e0f34fcd3308f3e
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 21795893477
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f30fbc3e3308ccdf337cc233c7f3c03c433c00c3c303cf3cf1
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 23075893477
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc230f80f100c3c300cf0ccd
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 1317493477
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc3ef0f8cf23337ccdf3c8cf1fcf00f10cf0030c0c3c303cf3cf1
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 10277493477
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf230f80f100c3c300cf0ccd
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 14117493477
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ff334cf2f3cbf3c03c433c00c3c303cf0ccd
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 20517493477
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30fbc3e33c8ccdf337cf2f3f3f3c33f033c00c3c303cf00f1
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21797493477
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf230f80f100c3c300cf0ccd
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 99253497
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccf0f3cfcf303c00c3030f0c033c
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f0f8c03330fccd33c7cf13334c3e
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 163253497
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf0ffc033c0cc0f3000c0c30f0c3f30
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc3e3cf8cc333373cdcc340cdc334fcd
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 227253497
noncomputable def c591tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x1472a76cc0001b289143a10034ca00027303000000000c0051c0003005070000c00000328914
noncomputable def c591tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x25466875700259427505df6509d4002432a75051d4ea64e14763a99383a1a998d0177c32a750
noncomputable def c591tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 21962021680) c591tlll c591tllr
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x5003287400000c5010003031404e8598d3a83a18d34ea248634d3a89216634ea0e8534d3a83a10d34ea248434d3a85170ca7e709527a1d5c7d49e8757177d3a99905176507e7248534d3a8
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134513040732) c591tll c591tlr
noncomputable def c591trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x5172a7a1f5f52a65075517a99a1f400109cc257d4003287401676ca1d0002a73094952a65075
noncomputable def c591trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x2540001c39d3998ea850050001c39d3a34ea8574e0d3aa15d3934ea857e44d3aa15f9234ea85
noncomputable def c591trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 87460276349) c591trll c591trlr
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x51d4273a8d476a64ea351d2a73a8c02676d42b00900350ad77c00d42b5dfa99910dd3832a19e2542a75db895109d76e74e8ea859801673070e74e4ea8599f913aa1667e48ea8599d3994219e
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134486165262) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39996934685) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 6 0x8ea4ea4272a76639dba998d34d30d36509cc0ca003000), (unpackWindows 10 2 6 0x7e45df51d5177d425474e009005000), c591t⟩
theorem c591tlll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlll.values = true := by
  decide +kernel
theorem c591tllr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tllr.values = true := by
  decide +kernel
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 21962021680) c591tlll c591tllr (by decide +kernel) c591tlll_closed c591tllr_closed
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134513040732) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trll.values = true := by
  decide +kernel
theorem c591trlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trlr.values = true := by
  decide +kernel
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 87460276349) c591trll c591trlr (by decide +kernel) c591trll_closed c591trlr_closed
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134486165262) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39996934685) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 419253497
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc33334c3e0cf0030f0c00f1
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 483253497
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc330f8ccd3f34f3e03c7ff00cf3f3000c3c30f3c030d
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 547253497
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf3e330cc3e33343cd3f3433e
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 3171253497
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e330c0f100c3c300cf0ccd
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 15971253497
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4f3c00c3c300cf3f3c
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccc3f334c3ef0fbcc3
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 739253497
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc3e3337ccdf0ccf3cfcf3c3c00c3c300cf00f1
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 803413497
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c3130f3c3c00c3030f0c033c
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3ef0cccf3f337c02f3c7c0d3334c3e
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 803573497
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf3031f0f033c00c3c3030f333c
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc3ef0cccf3f334c02c3c7c0d3337c02
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 803733497
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c31f0f033c00c3c3030f333c
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc3ef0cccf3000b002f034ccdf337c02
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 803893497
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf0c31f0f033c00c3c3030f333c
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3f337c02c3c7c0d3334c3e
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 804213497
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc02f034ccdf334c3e
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 804373497
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c3130f3c3c00c3c3000f033c
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cfc02f034ccdf334c3e
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 804533497
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccc3e3337ccdf00bc3e
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 805013497
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc32f034ccdf334c3e
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 805173497
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc32f034ccdf334c3e
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 805333497
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc32f034ccdf334c3e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 805493497
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc32f034ccdf334c3e
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 805973497
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc32f034ccdf334c3e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 806133497
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f3fbc3333ccc3e3337ccdf0c8cfe
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 867253497
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f334c3ef0fbf3c03c433c00c3c303cf0ccd
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 3619253497
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c700dffc033c0ff0f30fcc3c3000c0c300cc3cf0
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf3e33ccff3cf34fcd03370cd3334c3e
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 4899253497
noncomputable def c613tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x354d240000248de0c000000003289140000235ca2452d987000003000000000000c000147000003003661c00000c0000002a378300
noncomputable def c613tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x3662a36518499bb534ee8dc001470ca8d7780051e39235de0d9910d3ba37045cac00034ca003662a33a16c00d9ae8ce85b0d9914d3ba370
noncomputable def c613tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2373274916) c613tlll c613tllr
noncomputable def c613tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2d72b0034d3b83666c00d5b690d99bba366da445cac00d34ee266ed0032a3983666c00caa630d99bba39298c0003400ca8e60000dba392398
noncomputable def c613tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6ed980003287400050000ca1d00d980003287400000000c501b5cac34d34ee1172b4d34d3b8b5cad34d34ee000008de0c501
noncomputable def c613tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 306948649309112) c613tlrl c613tlrr
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3739745669508) c613tll c613tlr
noncomputable def c613trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1bb5c4d34eead9917034d3bab5bb5c0d34eead9917134d3bab403664ee8e4450001648d7287400000ca8de3500002392378d6645c0034eead
noncomputable def c613trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xd9a39236d7800059237870e00d9832a36d79bb660000070e3666d3ba33ad400050000070e00d9800001c3800052a37870e
noncomputable def c613trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 239259955547829) c613trll c613trlr
noncomputable def c613trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xd9a10ca8d93b99ba4000354ac00092a35d52b0002648d754adbb5c4d3bab8e9917034eeae39bb5c0d3bab8e9917134eeae3800090000d52b
noncomputable def c613trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x99ba53ba3664cd9914ee8dc6799bb53ba3719c000d9235e657000340003995e66ed0000e65700034a8d7995cd9910ca8dc67
noncomputable def c613trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 239286836844859) c613trrl c613trrr
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 673296256510862) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22183004701) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x4d3b834eeba3913ba38e48c32a392378a8de9235ca8d74d34c34d30034c00ca0000c0000), (unpackWindows 10 3 6 0x99bb5bb6600d99bb5c99170d99b36644000d000140000), c613t⟩
theorem c613tlll_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tlll.values = true := by
  decide +kernel
theorem c613tllr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tllr.values = true := by
  decide +kernel
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2373274916) c613tlll c613tllr (by decide +kernel) c613tlll_closed c613tllr_closed
theorem c613tlrl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tlrl.values = true := by
  decide +kernel
theorem c613tlrr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tlrr.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 306948649309112) c613tlrl c613tlrr (by decide +kernel) c613tlrl_closed c613tlrr_closed
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3739745669508) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trll_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trll.values = true := by
  decide +kernel
theorem c613trlr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trlr.values = true := by
  decide +kernel
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 239259955547829) c613trll c613trlr (by decide +kernel) c613trll_closed c613trlr_closed
theorem c613trrl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trrl.values = true := by
  decide +kernel
theorem c613trrr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trrr.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 239286836844859) c613trrl c613trrr (by decide +kernel) c613trrl_closed c613trrr_closed
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 673296256510862) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22183004701) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 17699253497
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0f3c00c3c300cf3f3c
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffc3e3337ccd30f8cf3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 1123253497
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33cf8cf33f34ccd0f34c3e0cf3cf0ffc033000c3c30fcc00f1
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 3811253497
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff00cf3f3000c3c300cc3cf0
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf33fccc3e33343cd3f34f3e
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 16611253497
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e33cc0f100c3c300cf0ccd
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 17891253497
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f13337ccd0cf0f3c00c3c30f0f3f3c
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33cfcf333fbcfef0cccff
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 2595893577
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0cc20c0f800f1000c0f03000cf030cd
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 15395893577
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f8033f0c0f8f0cd03308f03e0c3c4333c003c7f030000c0f03000cf030cd
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 100693577
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cf3f3ff0f0f033c03c3cf000c3c30fcc03f0
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3e33f8ffe3f340c203c43f13334c3e
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 164693577
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf8cfe3ff80c20fc4ccd3f34c3e
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 228693577
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83030f08fcd0308c3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 420693577
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0c0c0c23334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 548693577
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033cf80030308fcd0008c3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 612693577
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30330f8fcd0308f3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 740693577
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc3e3cf8fcd03c4ccd0f340c2
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 804693577
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff103c4cf1f3f0f3cfcf3ffcf0f3ff030f3f3000c3c30f3c033c
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8333f3f80fe33f8ffe3cf8c3ef0fbfcdf334fcd030bf3e
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1060693577
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c0cf3f3c03c3cf000c3c30fcc3ff0
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3e33f8ffe3f340c203c43f13334c3e
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1124693577
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ccc0c23334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1188693577
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ccc0c23334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1252693577
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f330f8fcd0308f3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 2597493577
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334c0f1f03c430cd30cf3c33c000c0f03000cf000f1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30fcc0f8330f3cc3ffcf20f3cb3cf23f3c8303e
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 15397493577
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc337f33c003c4f0f100cf0333c000c0f030fc0c0f33c
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0f3f8fcfeff3fbf03efc3340cf20c0f80cfe
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 102293577
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3e3cf80f23334fcd0fc83fc0cf00fcf3c0030f0c3f30ffc00f1
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 166293577
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3e3cf8fcd33343cd03c80f1ffc033cfcc0030f0c0330f3c00cd
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 230293577
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f033c3cf3cf000c3c30fcc3ff0
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf80fe0ff80f203c4ccd3f34c3e
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 422293577
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83c303c8ccd3f34c3e0cf3cf0ffc033000c3c30fcc00f1
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 550293577
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33cf80c303c8fcd0cc8c3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 614293577
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c30330f8fcd03c8f3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 742293577
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3e0ff80f23334fcd30f8ffc0cf0cfcf3c0030f0c3f30ffc00f1
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 806293577
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0fcc0f23334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 870293577
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33cf8cfe3ff80f203c4ccd3f34c3e
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1062293577
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c0cf3f3cf3c03f000c3c30fcc3ff0
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e33f8ffe3f340f203c43f13334c3e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 1126293577
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33cf8cfe3ff80f20fc4ccd3f34c3e
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1190293577
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83f30fc8fcd03c8c3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1254293577
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0fcc0f23334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 99253597
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030cfcd03c4ccd30fbff000f3f3000c3c30f3c033c
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 163253597
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c33f3430d3334c3e03c7ff00cf3f3000c3c30f3c000d
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 227253597
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3e0cf8f3e0f34fcd03c40cd333403e
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 2851253597
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c303e0330c00f1000c0f03000cf030cd
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 419253597
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030cfcd03c4ccd30fbcf0ffc033000c3c30fcc033c
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 483413597
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc0cc433cccf30fcf3c3ff000c3c30fcc303c
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf3e030ccc33308fc20c34ccd3f34c3e
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 483573597
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c7cf0ffc033c0cc0f3000c0c30f0c3f30
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e030ccc23f08c3e33373cdcc340cdc334fcd
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 483733597
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c03f30cc3c00330000c330303c0c03330
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc4033c03cf33ff03f3c333f03cfc0fff0
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd33f340ccd033c4c0cd0c334c3cd
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330ccf3e0fcf8c33e0f308c03e0c0f8333e
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 484213597
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330f8f3e3308ccd3f34fc20cc7ff00cf3f3000c3c30f3c00f1
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 484373597
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3e3cf8cc23334fcd3f080f10cf0331f3c0030f0c3f30ffc030d
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 484533597
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f833e3cf8cc233343cd3f34fc2
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 485813597
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc433c0ff3cf000c3c30fcc3ff0
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e030cff23334fcd33c8c3e
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 485973597
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ff00cf3f3000c3c300cc3cf0
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e3cf8cf233343cd3f34ff2
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 547573597
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13ffc0033c03cf0fcf0000c0f0303c3c0f3f0
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c333e0fcf803020c33433cd0ff34303e
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 547733597
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4033c03cf03ff00cfc0f3f03ffc03cf00c3c0f0f000cc000300c0c0f03003cc0fcf0
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c0f3e0fcf8033e000f8303e0ccf800c20ff3403020cf3400cd0c33403cd03f340cc2
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 547893597
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c330f8fcd0c08f3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 548213597
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030c3023334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 548373597
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c433c00c7cf000c3c30fcc3ff0
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e3cf83023334fcd3008f02
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 548533597
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c30c08fcd0008c3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 548693597
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cf80030c08fcd0008c3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 549013597
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e3cf8fcd03c4ccd0f34332
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 549493597
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33cf80c3330cc3e0f34fcd0cc833e
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 549973597
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030c3323334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 550133597
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330f8f3e03c8fcd0cc83f203c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 550293597
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030c3323334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 611253597
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c33cf8fcd30f800303c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 803253597
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e3334c0d3c34fcd0cf3ff000f3f3000c3c30f3c00f1
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 867253597
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f33334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 3491253597
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334c0f1f03c430cd30cf3c33c000c0f03000cf000f1
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30fff3cc330f3cc3f3cf3cc0f80cf30f3ccfcf3
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 9891253597
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f30f8ccd3f34f3e03c7ff00cf3f3000c3c30f3c000d
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 11171253597
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3cf80f3303c03e0334ccd3f34c3e
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 10019253597
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c0cf3f3cf3c03f000c3c30fcc3ff0
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccfe3ff80f33f34c3e0fc430d3334f3e
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 11299253597
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f3c3c3fc3ff00cf0cf0f3c033000c3c30fcc03f0
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cffe3cf8cfe03ccfcd30f8ccd03c43f10f3433e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 10083253597
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c433cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffe03ccccf30f8f3e0c34ccd3f34cfe
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 11363253597
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcfff033cffc3c3cfcf0cf0f3c033000c3c30fcc0ff0
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf33f8ffe03ccc3e0cf83cd0fc4ccd3f34f3e
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 1187413597
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3e03cc3c23334fcd30f83fc0cf00fcf3c0030f0c3f30ffc00f1
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1187573597
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3e3cf8fcd33343cd0f080f1ffc033cfcc0030f0c0330f3c00cd
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1188213597
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30f08ccd3f34c3e0cf3cf0ffc033000c3c30fcc00f1
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1188373597
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c433c0cc7cf000c3c30fcc3ff0
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf83c23334fcd3308fc2
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1188533597
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e0c08fcd00083c203c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 1188693597
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cf83330f08fcd0308c3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 1189173597
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc3f23334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1190133597
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc3f23334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 1190293597
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f330f8fcd0fc8f3e03c7ff00cf3f3000c3c30f3c0ccd
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 1251253597
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccc3e3334fcd3cfbff00cf3f3000c3c30f3c00f1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 99421297
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc400f13f0c7fc31f03c7c0f0fc030f030000c30030303c00c31
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbc0030c0fb303e3c3fb30cd0cc0bc30dfcfc4030d0c337f302
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
