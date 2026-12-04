import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c737M : Machine 4 := unpackMachine4 14862951217
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20ccb3323ccb0f10334c3100c0c3003c70cd
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f333bccec0cfc0e0338ff20fcb3f2ffcb0ce
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 14926951217
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332c3c40cd00c0c3003c70cd
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bccecfc8ff233cbcf20fcbff2
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 14990951217
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c3c40cd00c0c3003c70cd
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c0ffccec0ccc33ffcbc0e0fcb3f23fc8cce
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 15246951217
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3c40cd00c0c3003c70cd
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333fcbff2f3c83f2cfcbc0e
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 14222959217
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0cd0fcb0f100c0c3003c40cd
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcf03fc0c303ffc8ccef33b303
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 14286959217
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f230cbc3203c80cdc3340f100c0c30c3c4032
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03c0fc303cc0cf03333bcce3fcbff2303b003
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 14350959217
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c40cd00c0c3003c70cd
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f030f0c300fcf03f338303cc0ff03
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 14542959217
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0cf3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd333340c0d00334c0cd030c43c31cffc000310c0c400f1
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0033300c30ce0f33800030c0383c0e33f3400f200fc800ce
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0c3f330fcc33f0fc0c003f30c0c330333c0cc03f
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 14606959217
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccbf032030c8c0cd000c33030003c4f032
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc03030cc0c30ce00fcbf00e0303bc003
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3300), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 14670959217
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccd303340ccdcffc33cf0ccfc000f1cfcc333300fcc33c30000c330300ccc330f0
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3f030fc3f03300fccc3f00c0c00030300c30ce33f3403f20f3383303
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 14798959217
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03cccc03f0c3380fcd00fc83333303343ff0003c4f0f0000c330300cfc033cd
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 14926959217
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc8c32f0c8cf2c3c40cd00c0c3003c70cd
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33c0fc333ccccf33333bcce3fcbff2f03b033
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 15182959217
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400f1033c4c0cdcf3c333f0000c33030cc3c33ff0
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc3f33300fcc33f0f338033333f3403f20c3383333
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 14094975237
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0fc8cf1f3c40fd30300f100c303030c30f1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfceff3b03ff3383ce3fcbff2333b3ce
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 14094975277
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40f100c0c3030330f1
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2f0c83f2cfcbff2
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 14094975337
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd33c40f1c3c7cf1303000cc030c3000c3030f0c3c0c
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffff3b3ce3f3b03ff33bff2333b3f2f3f43f23fc83ce
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 14094975357
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef338ff20fcb3f2ffc80fd00f703d03c403030c0c0cc3c70fd
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 14094975397
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff33803fffcb3f23fc8ccec3f70f103f4c0c00c0c3003c43f2
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 14094975437
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4c3c00c0c30f0c3c3c
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2f3f43f2cfcbff2
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 14094975457
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce3fc83f2cfcbff203f40f1c3c4c3c00c0c30f0c70fd
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 14094975477
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce3fc83f2cfcbff2c3f70f103f4c3c00c0c3003c7c32
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 14094975537
noncomputable def c758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c758tll c758tlr
noncomputable def c758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333b3f23fcbff23ff7ffdc3f43fdcff43f2
noncomputable def c758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffffce0f3b3ce3f3b03f
noncomputable def c758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c758trl c758trr
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tll_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tll.values = true := by
  decide +kernel
theorem c758tlr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tlr.values = true := by
  decide +kernel
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c758tll c758tlr (by decide +kernel) c758tll_closed c758tlr_closed
theorem c758trl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trl.values = true := by
  decide +kernel
theorem c758trr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trr.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c758trl c758trr (by decide +kernel) c758trl_closed c758trr_closed
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 14094975557
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b03fffcb3f23fc8ccec3f70f103f4c3c00c0c3003c43f2
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 14094975577
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40f100c0c3030f30f1
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce00ff0ce3fcbff20338cce
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 14094975597
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fccce3fcbff2f3383f203f70fd03c403030c0c3cc3c73f2
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 14094983217
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce3fc83f2cfcbff203f70f130f7c3100c0c3003c70fd
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 14158991217
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff33b0033038ff2ffc8cce0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 14222991217
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03c80f100c0c3000c70f1
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0ecfc8ff2ffc8cce
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 14286991217
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3f403230cb0f100c0c3003c40fd
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0ecfc8ff2ffc8cce
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 14350991217
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc003c00ccceffc8c0ef33b3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 14478991217
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c30f0c30f1
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc0ecfc8ff2ffcbc0e
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 14542991217
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2f0c40f100c0c3030c70f1
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300ff0ceffc8c0e0338cce
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 14606991217
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0fd30cb0f100c0c3003c40fd
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0ecfc8ff2ffc8cce
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 14670991217
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233f7cfd0fcb0f103f7c3000c0c3003c70fd
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03ff33b003303bc0e3338c03
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 14798991217
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff33b0333038ff2ffc8cce0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 14862991217
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203f70fd0fc80f100c0c3030c70f1
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b03300ff0ceffc8c0e0338cce
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 14926991217
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0fd30cb0f100c0c3003c40fd
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0ccc0ecfc8ff2ffc8cce
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 14990991217
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc33f0cfcceffc8c0e333b033
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 15118991217
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdf3c00f100c0c3033c30f1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333fcbff2fff43f2cfc8c0e
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 15246991217
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4cf2f3cb0f100c0c3003c40fd
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0cfc0e3fcbff23038cce
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 14094999217
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c30f0c30f1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fcccecfc8ff2ffcbcce
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 14095015237
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c0333ff0003300c0fc33f000c303030c0ff0
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf13f33fcc33303cccf300f1
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbffd0fcb3f20ff73fdffc40fdc3f4ffd
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3bfcef3383cecf3b03f
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 14095015257
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001598ca04ee5b6e96c03b963bd6130ee5b6f584c000e01deae0003a5b7ab800000000600ee5800018000017acc600ee58ee96c0
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77000058f01dd7acd63c0004c65382000e000dc58003d66371672e001dd355cb825b74d50000dbd66740770003bad01dd74b6eb40000065382
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15686045) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x96dc03bb6f51deb7acee96b6e91dd3598c0018000), (unpackWindows 4 3 5 0x1dc772c0038000), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15686045) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 14095015277
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x770003cb539ce0000e08000000328100017a8ca040000f37a9d82a600010300038079bb800000000600ee6800018000019bd4600ee68f37854
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c14000e79dcd8007955e01dc0001a3c07766f568f00015194e0800380037169a0e0000e09534000038200000194e08003dea3716
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1130515923842) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f37cdeb7a8c0018000), (unpackWindows 11 3 5 0x1054dcd800ee3b9ad8295344d0741ce739c0038000), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1130515923842) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 14095015297
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec4d5755b8000f55d66c0ec480755b84b9201d56e0000567118000000000600ec480001804b92000060000380759b0
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb389d0000000ca040004e2328100003ace2752e48eab7543b123acdd10ec4aeb37444b92000dd512e4aeab754
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298377692600) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6538201d8baaea958972eabaa5725cbaaea958970eabaa5625c000ea95c970003aa501d83aaea95c970eabaa5
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x189755754cf725c01d52bdc9755754af625c01d533dc97000048f000e000d858003ce2361601d8000123c076567148f
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71717762) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675398821) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aba80755d663aceb38aeab1d57388c0018000), (unpackWindows 7 3 5 0xe4b989700ec4b9276240038000), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298377692600) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71717762) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675398821) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 14095015337
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc000ccfc0cf00fc0ff03cc0330ccc0c3000c3030f0c3f30
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf1ff333cc3f300f13330f0cfc3030c3033c0ccc303cc
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c782tll c782tlr
noncomputable def c782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f23ff43fdcff7ffd33f40fdc3f4ff10fc73f1ffc7cfd
noncomputable def c782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3ff3ce3f3bcceffc8cce0f3bfce
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trl.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trr.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 14095015357
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc00ff00f3c33cf00cfc33f300c3c33c30000c33030cccc330f0
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc73cccccf333fccccc333f0ccffc3300ccf03330cc
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c783tll c783tlr
noncomputable def c783trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f203fc8c3fd03ff4cffd303f4ccfd330f4c33d33cf403fd
noncomputable def c783trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccf3f303fcccff300fccc3f0f33833ce0ff38c33f
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783trl.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783trr.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 14095015397
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff1ccf33300ccc3333fcc0ffc333f003fc330f0000c330300cfc33ff0
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff33cfcc03f30cfcc0ff0cf380ff20c338cffd30ff40ffd00fc83fce
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 14095015437
noncomputable def c785tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c785tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f1cff0ffcfff03f1
noncomputable def c785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c785tll c785tlr
noncomputable def c785trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c785trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3bfcef3383cecf3b03f
noncomputable def c785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c785trl c785trr
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785tll_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tll.values = true := by
  decide +kernel
theorem c785tlr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tlr.values = true := by
  decide +kernel
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c785tll c785tlr (by decide +kernel) c785tll_closed c785tlr_closed
theorem c785trl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trl.values = true := by
  decide +kernel
theorem c785trr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trr.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c785trl c785trr (by decide +kernel) c785trl_closed c785trr_closed
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 14095015457
noncomputable def c786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff0c3c33f3cfccfc0ff000c0c300fc3ff0
noncomputable def c786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ff1ffc7c3dc3c43f1fff3c3103c73f1
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c786tll c786tlr
noncomputable def c786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3bfcef3383cecf3b03f
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c786t⟩
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tll.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tlr.values = true := by
  decide +kernel
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786trl.values = true := by
  decide +kernel
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786trr.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 14095015477
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x770003cb539ce0000e08000000328100017a8ca040000f37a9d8aa600012300038079bb800000000600ee6800018000019bd4600ee68f378d4
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c54000e79dcd8807955e01dc0001a3c07766f568f00015194e0800380037169a4e0000e09534800038200000194e08003dea3716
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267954877314) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f37cdeb7a8c0018000), (unpackWindows 11 3 5 0x1154dcd880ee3b9ad8a9534cd2749ce739c0038000), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267954877314) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 14095015537
noncomputable def c788tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c788tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c788tll c788tlr
noncomputable def c788trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333b3f23fcbff23ff7ffdc3f43fdcff43f2
noncomputable def c788trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffffce0f3b3ce3f3b03f
noncomputable def c788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c788trl c788trr
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c788t⟩
theorem c788tll_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tll.values = true := by
  decide +kernel
theorem c788tlr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tlr.values = true := by
  decide +kernel
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c788tll c788tlr (by decide +kernel) c788tll_closed c788tlr_closed
theorem c788trl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788trl.values = true := by
  decide +kernel
theorem c788trr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788trr.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c788trl c788trr (by decide +kernel) c788trl_closed c788trr_closed
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 14095015557
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc0c3c33f33f000c0c300fc0ff0
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13ff3ffc03c43f1
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccecfc8ff2ffcbffd0ff73fd3ff43f2
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffffce0f3b3ce3f3b03f
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 14095015577
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0c3c33f03fccfc0ff000c0c300fc3ff0
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ff103f70fd0fc73f1fff00f1c3c4ff1
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c790tll c790tlr
noncomputable def c790trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380cec338ccecfc8ff23ff7ffd0fcbff2
noncomputable def c790trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fcf38fceff3b03f
noncomputable def c790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c790trl c790trr
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790trl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790trl.values = true := by
  decide +kernel
theorem c790trr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790trr.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c790trl c790trr (by decide +kernel) c790trl_closed c790trr_closed
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 14095015597
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc733fccfff000f103fc3303c000c330300cfc330fc
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce03ff403f203fc83fce
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 14095023237
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc33000c00c303030c300c
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1cf30fcc03c4cf1
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c792tll c792tlr
noncomputable def c792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce3fcbff233383f2ffc40fdc3f73f2
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fcf38fceff380ff
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trl.values = true := by
  decide +kernel
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 14095023297
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00ffc03f20c3380fce003c433f1000c330300c330c0fd
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 14095023337
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c0c30ff0003300cf0c0f3000c303030c0cf0
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f13c30ccc3f30cf1
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbffd0fcb3f20ff73fdc3f4cfdf3f4ffd
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff3f3bfcef3383cecf3b03f
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 14095023357
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dffc403dc0f73f133c7cf10fc4ff1
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf338ff2ffc8ccecff43f203f70fd0ff73f2
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03fcf38fceff3b33f
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 14095023397
noncomputable def c796tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0c3033c0c0c
noncomputable def c796tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c796tll c796tlr
noncomputable def c796trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf38ccecfc8ff2ffcbcce
noncomputable def c796trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c796trl c796trr
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c796t⟩
theorem c796tll_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tll.values = true := by
  decide +kernel
theorem c796tlr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tlr.values = true := by
  decide +kernel
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c796tll c796tlr (by decide +kernel) c796tll_closed c796tlr_closed
theorem c796trl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796trl.values = true := by
  decide +kernel
theorem c796trr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796trr.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c796trl c796trr (by decide +kernel) c796trl_closed c796trr_closed
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 14095023437
noncomputable def c797tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c00c0c30f0c3c3c
noncomputable def c797tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4ff1c3c43f1cfc7ff1
noncomputable def c797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c797tll c797tlr
noncomputable def c797trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce3fcbff233383f2cff4ffdfff73f2
noncomputable def c797trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fcf38fceff380ff
noncomputable def c797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c797trl c797trr
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c797t⟩
theorem c797tll_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tll.values = true := by
  decide +kernel
theorem c797tlr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tlr.values = true := by
  decide +kernel
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c797tll c797tlr (by decide +kernel) c797tll_closed c797tlr_closed
theorem c797trl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797trl.values = true := by
  decide +kernel
theorem c797trr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797trr.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c797trl c797trr (by decide +kernel) c797trl_closed c797trr_closed
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 14095023457
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f0c40f1c3c4cfc00c0c3030f0ffc
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fd3fc7ff1f0f70fd
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bff2333b3f23ff7ffd0fc8ff2
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fcf38fceff380ff
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 14095023537
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f1cff0ffc03c43f1
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c799tll c799tlr
noncomputable def c799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccecfc8ff2ffcbffd0ff73fd3ff43f2
noncomputable def c799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffffce0f3b3ce3f3b03f
noncomputable def c799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c799trl c799trr
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799trl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trl.values = true := by
  decide +kernel
theorem c799trr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799trr.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c799trl c799trr (by decide +kernel) c799trl_closed c799trr_closed
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 14095023557
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdffc73f13fc40fdc3c4ffc03c4c3c00c0c3033f03f1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fffcec0ff0ffcf3bcce0f3bff2cfc8ff23338fce
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 14095023577
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3f43f2ffc73f13fc40fdc3c4ffc03c4c3c00c0c3033f03f1
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fffce00fc0ffcf3bcce0f3b0ceffc80ce3338fce
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 14095023597
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43f2ffc73f13fc40fdc3c4ffc03c4c3c00c0c3033f03f1
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffff3b03fc3fc3cecf38cce3fcbff2f338fce
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 14095031217
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0ffff2cfc8ff233380fdc3f40f100c0c30c3c43f2
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 14223039217
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcfc3ff0c3c3ffc8ccef33b3c3
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 14287039217
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c40fd00c0c3003c70fd
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3f0ffc300fc3c3c338ccef33b3c3
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 14543039217
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc033f0ccfc03ff0cc3c03cf0000c330300c3c33cf0
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f403fd30ff400f10ccc40f310fcc40f3d
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3330c3cce3030c0cc30fc3830ce033c803f20cc380cce
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc3fc30cf0c0fc333f0cc03f
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50115) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50115) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 14607039217
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc80f0e0cfcbff3200fc8f3f20fccbc0fd03cc800f1000c33030303f4ff32
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00fcf3c3f0f0c33c3fcf0ff0ce00f0c30ce3fc3bff0e3c338c3c3
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 14671039217
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff4c0fdcffc000f1333f433f0ccfc33c30000c33030cfcc03ff0
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccf3f0ff0cc03f330fc0f030cf0c00030c3383cce0300c0fc3
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 14927039217
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcff3ffcc3f3ffc8ccef33b3f3
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 15374887217
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f33380cec33bcce3fc83f2cfc80f100c0c31c3c7ff2
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 16654887217
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33b03f3fcbff2333bc320fcb0f100c00f130cb3f2
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 17998887217
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff233383f2cfc8ff2c3c4cf100c303003c7cf1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ffff38c030f3b3ce3f3bc03
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 18062887217
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f233cbcf203c70f100c0031c0c40f2
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b003300fc0e3fcbff23038cce
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 18318887237
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03c0fccce3fcbff2f33b0f10fcb00c00c000c03c73f2
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 18318887277
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcce300fff2cfc8ff2333bc3200c8c3203c4030003300cc3c43f2
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 18318887377
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c80f100c000cc0330f1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce300fff20fcb3f23fc8cce
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 18318887397
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc00030c00f3003003c403f2000c0000c3003030ce
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 18318887457
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f10fc8c3100c003cc0f00f1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fccceffc80cec33bcce
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 18318887477
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff338c03ffcb3f23fc8ccef0cb0f130cb03c00c003c03c43f2
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 18318887497
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03c0fccce3fcbff2f33b0f10fcb03c00c003c03c73f2
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 18318887597
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce003c40cf100fc8033c000c00330300f0c33c
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cff3cc3300fc0cc3cc00c30c3cc30c3cc3
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 18382935217
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334c00d33034c30d00cc000f1000c030300f0c00cf1
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cff3cc3300fccc3fcf00f33030c3383ccecc00f30c3
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 18638903217
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33c0fcccef33b0333fcbff2c3c83f2cfc8c0e
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 18638911217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33803330cf00e3fcbff20038cce
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 18638919217
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cf03f3338ff2ffcbcce0fc8ccdf3340f100c3c30c3c73f2
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 18638983217
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcce30cfff2cfc8ff2333bcfdf0f4cfd03c4030f0c3c31c3c43f2
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 18638991217
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b03330cfc0e3fcbff23038cce
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 18638999217
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc33c0ffcceffc8cce30cf3f2f3f43f2c3c4030f0c00f133f4ff2
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 18639023217
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdcfc4ff1ffc70f100c3c3003c43f1
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbffd0ff73fd3ff43f2
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30cfc33c0fcfcef3383cecf3bfce
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 18639031217
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff233383f2cfc8ff2c3c4cfd00c3c3003c7cfd
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ffff38c330f3b3ce3f3bc33
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 18639039217
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff233383f2cfc8ff2c3c4cfd00c3c3003c7cfd
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff30cfc33c0ffcff
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 18702887217
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cf03fffc8ccef3383f2cfc80f100c3c31c3c4ff2
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 18958887237
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cf03f3338ff2ffcbcce0fc80f1c3c40cc00c000cc3333f2
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 18958887277
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c40cc00c00f0c3c30cc
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e3fcbff200383f2cfc4ff1ffc73f2
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00ccc33f0ccfcef3383cecf3bfce
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 18958887297
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff33bff23338c33cfcb0f10fcb0cc00c00cc03c4ff2
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 18958887397
noncomputable def c836tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f0cc03330cccc0c33330cc000c00cf030330f0cc
noncomputable def c836tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff303fcccff30ffccfcf300fcc0cf3333cc3cf30cfcc
noncomputable def c836tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c836tlll c836tllr
noncomputable def c836tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc3fcecc0ccf0330c3383cce00fc403f203fc833ce
noncomputable def c836tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf30f33c3cff0f30fccf3f330cccf333303ccc30f3
noncomputable def c836tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c836tlrl c836tlrr
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c836tll c836tlr
noncomputable def c836trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3ccfccf3f33f3cffcf30cfcff3f3
noncomputable def c836trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff333f3ccfff33f00cfcc33fcc0fcf03ffc0fc333f
noncomputable def c836trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c836trll c836trlr
noncomputable def c836trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3fcf0fffc3fcccffffcfcc0ff0fcff3f3f3fcff30ff
noncomputable def c836trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff33fff3fff3fffcf3ffff3fcc3ffccffff3ff
noncomputable def c836trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64767) c836trrl c836trrr
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53055) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c836t⟩
theorem c836tlll_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tlll.values = true := by
  decide +kernel
theorem c836tllr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tllr.values = true := by
  decide +kernel
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c836tlll c836tllr (by decide +kernel) c836tlll_closed c836tllr_closed
theorem c836tlrl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tlrl.values = true := by
  decide +kernel
theorem c836tlrr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tlrr.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c836tlrl c836tlrr (by decide +kernel) c836tlrl_closed c836tlrr_closed
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trll_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trll.values = true := by
  decide +kernel
theorem c836trlr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trlr.values = true := by
  decide +kernel
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c836trll c836trlr (by decide +kernel) c836trll_closed c836trlr_closed
theorem c836trrl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trrl.values = true := by
  decide +kernel
theorem c836trrr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trrr.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64767) c836trrl c836trrr (by decide +kernel) c836trrl_closed c836trrr_closed
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53055) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 18958887497
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8cfc00c00fcc3f3cfc
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fcc33ffc8ccef33bc33
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 18958887577
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33c0fccce3fcbff2f33b0f10fcb0fc00c00fc03c73f2
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 18958887597
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f0fc03ff0cffc0c3f330fc000c00ff0303f0f0fc
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccf033fc0cc33f30cf383fce00fc80ff20c33b3033
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fcc0ff0c3ff30ffcc0fcf03f0ffcf3ff3300fff03f
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffccfffcfffcffffccffcf3ff00ffcc3ff0cffff3ff
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 19022935217
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f34c0cd03334c3cd0fcc000f1000c003300ccc00cf1
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cff3ff3300fcc33fcc3cf3cf30c3383ccecc0cf33f3
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 20494895237
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0f343f233380cc00c0cf000300f1
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 20494895257
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0f343f233380f100c0cf0033000d
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 20494895297
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103303cc03c43f000c00f033c0ff0
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0fc8cce3f3b03f
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 20494895337
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc3f2333b03f03300f100c033033c03cd
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 20494895437
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f103370fc30f00fc03c7cf000f3c3000c0c3033c303c
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0ffff2cfc8ff23338fcdff343cd3337ccdcf343f2
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 20494895457
noncomputable def c846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f00fccfc0ff0ffc0cf0f3c00f000c3030c3c03f0
noncomputable def c846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f10ff33fc30c4cf1
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c846tll c846tlr
noncomputable def c846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b3f23fcbff23f37fcd33343cdcf343f2
noncomputable def c846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3bfcef3383cecf3803f
noncomputable def c846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c846trl c846trr
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tll.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tlr.values = true := by
  decide +kernel
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846trl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846trl.values = true := by
  decide +kernel
theorem c846trr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846trr.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c846trl c846trr (by decide +kernel) c846trl_closed c846trr_closed
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 20494895497
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0fc8ccec0fc0f100c0cf003f03cd
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 20494895537
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff33383cd0fc8fce03c40fc0ff03f000c0cf03fc03f1
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 20494895557
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f383f2333b03f0fc43fc03c4ff000c0cf003f03cd
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 20494895577
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f233380f100c0cf003f03cd
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
