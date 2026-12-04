import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c4895M : Machine 4 := unpackMachine4 18367047237
noncomputable def c4895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1f3c4ff103c4f0cfc30cf130330f0cfc033000c3030ccc3c0c
noncomputable def c4895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcff0f0ff03f30fffe0ff8ffef00ffc3
noncomputable def c4895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4895tl c4895tr
noncomputable def c4895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4895t⟩
theorem c4895tl_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895tl.values = true := by
  decide +kernel
theorem c4895tr_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895tr.values = true := by
  decide +kernel
theorem c4895t_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4895tl c4895tr (by decide +kernel) c4895tl_closed c4895tr_closed
noncomputable def c4895 : VerifiedNonhalting4 := ⟨c4895M,
  GhostNGram.check_neverHalts c4895M c4895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4895t_closed)⟩
noncomputable def c4896M : Machine 4 := unpackMachine4 18306263297
noncomputable def c4896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333700dc3c400d0337c0c00c7c3000c0c3030300f1
noncomputable def c4896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0fcff2ffc83f203cb0f2cfcb003
noncomputable def c4896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4896tl c4896tr
noncomputable def c4896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4896t⟩
theorem c4896tl_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896tl.values = true := by
  decide +kernel
theorem c4896tr_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896tr.values = true := by
  decide +kernel
theorem c4896t_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4896tl c4896tr (by decide +kernel) c4896tl_closed c4896tr_closed
noncomputable def c4896 : VerifiedNonhalting4 := ⟨c4896M,
  GhostNGram.check_neverHalts c4896M c4896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4896t_closed)⟩
noncomputable def c4897M : Machine 4 := unpackMachine4 18306295297
noncomputable def c4897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10334f0cf03030cfc30f30fcc3c3000c0c300cc0c0c
noncomputable def c4897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcfccffc30fcc3f0ff303fc0f003f3343f2f00c0c3
noncomputable def c4897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4897tl c4897tr
noncomputable def c4897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4897t⟩
theorem c4897tl_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897tl.values = true := by
  decide +kernel
theorem c4897tr_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897tr.values = true := by
  decide +kernel
theorem c4897t_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4897tl c4897tr (by decide +kernel) c4897tl_closed c4897tr_closed
noncomputable def c4897 : VerifiedNonhalting4 := ⟨c4897M,
  GhostNGram.check_neverHalts c4897M c4897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4897t_closed)⟩
noncomputable def c4898M : Machine 4 := unpackMachine4 18306303297
noncomputable def c4898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf030f3000c0c30f0c3f30
noncomputable def c4898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400d00c433103c4c0d
noncomputable def c4898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c4898tll c4898tlr
noncomputable def c4898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcfcc3fc30fcc3f0ff303c00fc0303c80cd3337ccd0fcbf03
noncomputable def c4898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4898tl c4898tr
noncomputable def c4898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4898t⟩
theorem c4898tll_closed : every (GhostNGram.checkLocal c4898M c4898S 1) c4898tll.values = true := by
  decide +kernel
theorem c4898tlr_closed : every (GhostNGram.checkLocal c4898M c4898S 1) c4898tlr.values = true := by
  decide +kernel
theorem c4898tl_closed : every (GhostNGram.checkLocal c4898M c4898S 1) c4898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c4898tll c4898tlr (by decide +kernel) c4898tll_closed c4898tlr_closed
theorem c4898tr_closed : every (GhostNGram.checkLocal c4898M c4898S 1) c4898tr.values = true := by
  decide +kernel
theorem c4898t_closed : every (GhostNGram.checkLocal c4898M c4898S 1) c4898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4898tl c4898tr (by decide +kernel) c4898tl_closed c4898tr_closed
noncomputable def c4898 : VerifiedNonhalting4 := ⟨c4898M,
  GhostNGram.check_neverHalts c4898M c4898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4898t_closed)⟩
noncomputable def c4899M : Machine 4 := unpackMachine4 18306319297
noncomputable def c4899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccdfc3030c3c300f13030f30fcc3c3000c0c300cc3c0c
noncomputable def c4899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfccff0cffcc3f0fcf3fc30ff03030c303c00fc03cc0ccc3
noncomputable def c4899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4899tl c4899tr
noncomputable def c4899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4899t⟩
theorem c4899tl_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899tl.values = true := by
  decide +kernel
theorem c4899tr_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899tr.values = true := by
  decide +kernel
theorem c4899t_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4899tl c4899tr (by decide +kernel) c4899tl_closed c4899tr_closed
noncomputable def c4899 : VerifiedNonhalting4 := ⟨c4899M,
  GhostNGram.check_neverHalts c4899M c4899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4899t_closed)⟩
noncomputable def c4900M : Machine 4 := unpackMachine4 18306335297
noncomputable def c4900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccffc00fcfd0fcbc0303f7c0c03c7c3000c0c303030cfd
noncomputable def c4900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4900t⟩
theorem c4900t_closed : every (GhostNGram.checkLocal c4900M c4900S 1) c4900t.values = true := by
  decide +kernel
noncomputable def c4900 : VerifiedNonhalting4 := ⟨c4900M,
  GhostNGram.check_neverHalts c4900M c4900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4900t_closed)⟩
noncomputable def c4901M : Machine 4 := unpackMachine4 18306359297
noncomputable def c4901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3fc00fcfd0fcbc0303f7c0c03c7c3000c0c303030cfd
noncomputable def c4901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4901t⟩
theorem c4901t_closed : every (GhostNGram.checkLocal c4901M c4901S 1) c4901t.values = true := by
  decide +kernel
noncomputable def c4901 : VerifiedNonhalting4 := ⟨c4901M,
  GhostNGram.check_neverHalts c4901M c4901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4901t_closed)⟩
noncomputable def c4902M : Machine 4 := unpackMachine4 18306375297
noncomputable def c4902tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b8d1b9b2c04a346e6cb0077d1b9b2c7da20052cb23688014b2c7ae346e6cb1eb88014b2c8ae20052cb000065b991c0000000060000051b991c01de0022cb01288014b2c
noncomputable def c4902tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b880146d804a20051b6007780146d8000146e5b2000065b96c87ae20051b60128e5b9b2c7da396e6cb1eb8e5b9b2c8da346e6cb0077e5b9b2c8ae396e6cb2368e5b9b2c
noncomputable def c4902tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158440979244) c4902tlll c4902tllr
noncomputable def c4902tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f68e5b96d88da396e5b622b8e5b96d801df96e5b61eb8e5b96d804a396e5b60128d1b96d87da346e5b61eb8d1b96d88da20051b60077d1b96d88ae346e5b62368d1b96d8
noncomputable def c4902tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d1b028dcc53bd6dcb731571b028dcc500240a37314efb028dcc5946c0a37315715828dcc594560a37314003b72dcbd0000dcb4a04003828dcbd3bd60a37316d15828dcc5
noncomputable def c4902tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4902tlrl c4902tlrr
noncomputable def c4902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158355367640) c4902tll c4902tlr
noncomputable def c4902trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38003797000edcb5e5cef5800040300000194e0800065a538201de000163d71b372dcc5946cdcb7314009372dcc59456dcb7316d15b72dcc53becdcb7316d1b372dcc5
noncomputable def c4902trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77e5b95b77ae396e56ddf68d1b95b78ae346e56dc128d1b95b78da346e56de36880145b701df46e56dc12880145b77ae200516de2b880145b77da200516ddeb8d1b95b7
noncomputable def c4902trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029449976355) c4902trll c4902trlr
noncomputable def c4902trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2515828d8e7b4560a3639cef5828d8e7946c000294ed1b0000a535c560a3639e5158000a53b456000294e368e5b95b704a396e56ddf68e5b95b75c56000294d71b0000a53
noncomputable def c4902trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x251b372d8e7b46cdcb639cefb372d8e7b456dcb639c009372d8e75c6cdcb639cef5b72d8e75c56dcb639e51b028d8e73bec0a3639d71b028d8e7b46c0a3639e515b72d8e7
noncomputable def c4902trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2418596071) c4902trrl c4902trrr
noncomputable def c4902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386095216055) c4902trl c4902trr
noncomputable def c4902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586377186501) c4902tl c4902tr
noncomputable def c4902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e68dc80146e5a0a340018000), (unpackWindows 17 3 5 0x5a36946cb8d8efb00128da2fb44128c5717ae203bed15ca2b5c5677ac0038000), c4902t⟩
theorem c4902tlll_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902tlll.values = true := by
  decide +kernel
theorem c4902tllr_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902tllr.values = true := by
  decide +kernel
theorem c4902tll_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158440979244) c4902tlll c4902tllr (by decide +kernel) c4902tlll_closed c4902tllr_closed
theorem c4902tlrl_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902tlrl.values = true := by
  decide +kernel
theorem c4902tlrr_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902tlrr.values = true := by
  decide +kernel
theorem c4902tlr_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4902tlrl c4902tlrr (by decide +kernel) c4902tlrl_closed c4902tlrr_closed
theorem c4902tl_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158355367640) c4902tll c4902tlr (by decide +kernel) c4902tll_closed c4902tlr_closed
theorem c4902trll_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902trll.values = true := by
  decide +kernel
theorem c4902trlr_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902trlr.values = true := by
  decide +kernel
theorem c4902trl_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029449976355) c4902trll c4902trlr (by decide +kernel) c4902trll_closed c4902trlr_closed
theorem c4902trrl_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902trrl.values = true := by
  decide +kernel
theorem c4902trrr_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902trrr.values = true := by
  decide +kernel
theorem c4902trr_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2418596071) c4902trrl c4902trrr (by decide +kernel) c4902trrl_closed c4902trrr_closed
theorem c4902tr_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386095216055) c4902trl c4902trr (by decide +kernel) c4902trl_closed c4902trr_closed
theorem c4902t_closed : every (GhostNGram.checkLocal c4902M c4902S 2) c4902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586377186501) c4902tl c4902tr (by decide +kernel) c4902tl_closed c4902tr_closed
noncomputable def c4902 : VerifiedNonhalting4 := ⟨c4902M,
  GhostNGram.check_neverHalts c4902M c4902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4902t_closed)⟩
noncomputable def c4903M : Machine 4 := unpackMachine4 18306383297
noncomputable def c4903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f103f4cfd3033c0c00c0c30f0c00f1
noncomputable def c4903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffc00fc033ff7ffd0fcbc3f
noncomputable def c4903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4903tl c4903tr
noncomputable def c4903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4903t⟩
theorem c4903tl_closed : every (GhostNGram.checkLocal c4903M c4903S 1) c4903tl.values = true := by
  decide +kernel
theorem c4903tr_closed : every (GhostNGram.checkLocal c4903M c4903S 1) c4903tr.values = true := by
  decide +kernel
theorem c4903t_closed : every (GhostNGram.checkLocal c4903M c4903S 1) c4903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4903tl c4903tr (by decide +kernel) c4903tl_closed c4903tr_closed
noncomputable def c4903 : VerifiedNonhalting4 := ⟨c4903M,
  GhostNGram.check_neverHalts c4903M c4903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4903t_closed)⟩
noncomputable def c4904M : Machine 4 := unpackMachine4 18306399297
noncomputable def c4904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233f7cfd03c4f0cfc300fd3030f30fcc3c3000c0c300cc3c0c
noncomputable def c4904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcffcf0fcc30f0ff03f00f303c30ffc3
noncomputable def c4904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c4904tl c4904tr
noncomputable def c4904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4904t⟩
theorem c4904tl_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904tl.values = true := by
  decide +kernel
theorem c4904tr_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904tr.values = true := by
  decide +kernel
theorem c4904t_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c4904tl c4904tr (by decide +kernel) c4904tl_closed c4904tr_closed
noncomputable def c4904 : VerifiedNonhalting4 := ⟨c4904M,
  GhostNGram.check_neverHalts c4904M c4904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4904t_closed)⟩
noncomputable def c4905M : Machine 4 := unpackMachine4 18306247337
noncomputable def c4905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcbc03f0ffc0c00c000c30300f1
noncomputable def c4905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4905t⟩
theorem c4905t_closed : every (GhostNGram.checkLocal c4905M c4905S 1) c4905t.values = true := by
  decide +kernel
noncomputable def c4905 : VerifiedNonhalting4 := ⟨c4905M,
  GhostNGram.check_neverHalts c4905M c4905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4905t_closed)⟩
noncomputable def c4906M : Machine 4 := unpackMachine4 18306263357
noncomputable def c4906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1003403100c0c0cf033031
noncomputable def c4906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0fc3f203c8cf2f3cbc03
noncomputable def c4906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4906tl c4906tr
noncomputable def c4906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4906t⟩
theorem c4906tl_closed : every (GhostNGram.checkLocal c4906M c4906S 1) c4906tl.values = true := by
  decide +kernel
theorem c4906tr_closed : every (GhostNGram.checkLocal c4906M c4906S 1) c4906tr.values = true := by
  decide +kernel
theorem c4906t_closed : every (GhostNGram.checkLocal c4906M c4906S 1) c4906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4906tl c4906tr (by decide +kernel) c4906tl_closed c4906tr_closed
noncomputable def c4906 : VerifiedNonhalting4 := ⟨c4906M,
  GhostNGram.check_neverHalts c4906M c4906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4906t_closed)⟩
noncomputable def c4907M : Machine 4 := unpackMachine4 18306279357
noncomputable def c4907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33400f100034300d0c030f00c000c03030000300031
noncomputable def c4907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc003f0c0fcf03f0c00cf00300fc800033000ff003
noncomputable def c4907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c4907tl c4907tr
noncomputable def c4907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c4907t⟩
theorem c4907tl_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907tl.values = true := by
  decide +kernel
theorem c4907tr_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907tr.values = true := by
  decide +kernel
theorem c4907t_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c4907tl c4907tr (by decide +kernel) c4907tl_closed c4907tr_closed
noncomputable def c4907 : VerifiedNonhalting4 := ⟨c4907M,
  GhostNGram.check_neverHalts c4907M c4907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4907t_closed)⟩
noncomputable def c4908M : Machine 4 := unpackMachine4 18306295357
noncomputable def c4908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3f0fcbc0d03cbc03003403103c4c0c00c000cf030c0d
noncomputable def c4908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4908t⟩
theorem c4908t_closed : every (GhostNGram.checkLocal c4908M c4908S 1) c4908t.values = true := by
  decide +kernel
noncomputable def c4908 : VerifiedNonhalting4 := ⟨c4908M,
  GhostNGram.check_neverHalts c4908M c4908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4908t_closed)⟩
noncomputable def c4909M : Machine 4 := unpackMachine4 18306303357
noncomputable def c4909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff00c0f20fc8c3f30340f10037c0c00c0c0c00c7c0d
noncomputable def c4909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4909t⟩
theorem c4909t_closed : every (GhostNGram.checkLocal c4909M c4909S 1) c4909t.values = true := by
  decide +kernel
noncomputable def c4909 : VerifiedNonhalting4 := ⟨c4909M,
  GhostNGram.check_neverHalts c4909M c4909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4909t_closed)⟩
noncomputable def c4910M : Machine 4 := unpackMachine4 18306319357
noncomputable def c4910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c400d3037c0c00c000c3030031
noncomputable def c4910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc030fc8003300c03f
noncomputable def c4910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4910tl c4910tr
noncomputable def c4910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4910t⟩
theorem c4910tl_closed : every (GhostNGram.checkLocal c4910M c4910S 1) c4910tl.values = true := by
  decide +kernel
theorem c4910tr_closed : every (GhostNGram.checkLocal c4910M c4910S 1) c4910tr.values = true := by
  decide +kernel
theorem c4910t_closed : every (GhostNGram.checkLocal c4910M c4910S 1) c4910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4910tl c4910tr (by decide +kernel) c4910tl_closed c4910tr_closed
noncomputable def c4910 : VerifiedNonhalting4 := ⟨c4910M,
  GhostNGram.check_neverHalts c4910M c4910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4910t_closed)⟩
noncomputable def c4911M : Machine 4 := unpackMachine4 18306335357
noncomputable def c4911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc03f0ffcfd03f4cfd0fc8c3d03c403d303003030c3c30f033c3d
noncomputable def c4911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4911t⟩
theorem c4911t_closed : every (GhostNGram.checkLocal c4911M c4911S 1) c4911t.values = true := by
  decide +kernel
noncomputable def c4911 : VerifiedNonhalting4 := ⟨c4911M,
  GhostNGram.check_neverHalts c4911M c4911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4911t_closed)⟩
noncomputable def c4912M : Machine 4 := unpackMachine4 18306351357
noncomputable def c4912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f230cbc32f00c03d30f7c0c00c0c0c03c7c3d
noncomputable def c4912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4912t⟩
theorem c4912t_closed : every (GhostNGram.checkLocal c4912M c4912S 1) c4912t.values = true := by
  decide +kernel
noncomputable def c4912 : VerifiedNonhalting4 := ⟨c4912M,
  GhostNGram.check_neverHalts c4912M c4912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4912t_closed)⟩
noncomputable def c4913M : Machine 4 := unpackMachine4 18306359357
noncomputable def c4913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0fcc0303c83f2f00cc3d03c403df0300300030c0c00c7c3d
noncomputable def c4913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4913t⟩
theorem c4913t_closed : every (GhostNGram.checkLocal c4913M c4913S 1) c4913t.values = true := by
  decide +kernel
noncomputable def c4913 : VerifiedNonhalting4 := ⟨c4913M,
  GhostNGram.check_neverHalts c4913M c4913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4913t_closed)⟩
noncomputable def c4914M : Machine 4 := unpackMachine4 18306375357
noncomputable def c4914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f43f10cc40f100f4cccfc300ccf03003003c0c0c3c33ccc
noncomputable def c4914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccffff0ff03f30c3f2fcf40f2f00cc3f
noncomputable def c4914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4914tl c4914tr
noncomputable def c4914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4914t⟩
theorem c4914tl_closed : every (GhostNGram.checkLocal c4914M c4914S 1) c4914tl.values = true := by
  decide +kernel
theorem c4914tr_closed : every (GhostNGram.checkLocal c4914M c4914S 1) c4914tr.values = true := by
  decide +kernel
theorem c4914t_closed : every (GhostNGram.checkLocal c4914M c4914S 1) c4914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4914tl c4914tr (by decide +kernel) c4914tl_closed c4914tr_closed
noncomputable def c4914 : VerifiedNonhalting4 := ⟨c4914M,
  GhostNGram.check_neverHalts c4914M c4914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4914t_closed)⟩
noncomputable def c4915M : Machine 4 := unpackMachine4 18306383357
noncomputable def c4915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fd03c43f100c0c0cf03003d
noncomputable def c4915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fcbc030ff4ffdfff7c3f
noncomputable def c4915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4915tl c4915tr
noncomputable def c4915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4915t⟩
theorem c4915tl_closed : every (GhostNGram.checkLocal c4915M c4915S 1) c4915tl.values = true := by
  decide +kernel
theorem c4915tr_closed : every (GhostNGram.checkLocal c4915M c4915S 1) c4915tr.values = true := by
  decide +kernel
theorem c4915t_closed : every (GhostNGram.checkLocal c4915M c4915S 1) c4915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4915tl c4915tr (by decide +kernel) c4915tl_closed c4915tr_closed
noncomputable def c4915 : VerifiedNonhalting4 := ⟨c4915M,
  GhostNGram.check_neverHalts c4915M c4915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4915t_closed)⟩
noncomputable def c4916M : Machine 4 := unpackMachine4 18306399357
noncomputable def c4916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0fc80f100f4c3df030f0c00c03303033f0c
noncomputable def c4916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccff30ffc3ffc0c0c3f30cf3f
noncomputable def c4916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4916tl c4916tr
noncomputable def c4916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4916t⟩
theorem c4916tl_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916tl.values = true := by
  decide +kernel
theorem c4916tr_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916tr.values = true := by
  decide +kernel
theorem c4916t_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4916tl c4916tr (by decide +kernel) c4916tl_closed c4916tr_closed
noncomputable def c4916 : VerifiedNonhalting4 := ⟨c4916M,
  GhostNGram.check_neverHalts c4916M c4916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4916t_closed)⟩
noncomputable def c4917M : Machine 4 := unpackMachine4 18325447377
noncomputable def c4917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff300cc0ef03bc030fc80f100c8c0c00c000cf03000e
noncomputable def c4917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4917t⟩
theorem c4917t_closed : every (GhostNGram.checkLocal c4917M c4917S 1) c4917t.values = true := by
  decide +kernel
noncomputable def c4917 : VerifiedNonhalting4 := ⟨c4917M,
  GhostNGram.check_neverHalts c4917M c4917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4917t_closed)⟩
noncomputable def c4918M : Machine 4 := unpackMachine4 18335047377
noncomputable def c4918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380320fcbc0c00c000c30300f1
noncomputable def c4918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc03f038003300c03f
noncomputable def c4918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4918tl c4918tr
noncomputable def c4918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4918t⟩
theorem c4918tl_closed : every (GhostNGram.checkLocal c4918M c4918S 1) c4918tl.values = true := by
  decide +kernel
theorem c4918tr_closed : every (GhostNGram.checkLocal c4918M c4918S 1) c4918tr.values = true := by
  decide +kernel
theorem c4918t_closed : every (GhostNGram.checkLocal c4918M c4918S 1) c4918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4918tl c4918tr (by decide +kernel) c4918tl_closed c4918tr_closed
noncomputable def c4918 : VerifiedNonhalting4 := ⟨c4918M,
  GhostNGram.check_neverHalts c4918M c4918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4918t_closed)⟩
noncomputable def c4919M : Machine 4 := unpackMachine4 18357447377
noncomputable def c4919tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc0c30f0cfc30c0c00c00f00033c0c
noncomputable def c4919tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f200f8032f3300f10fc4332
noncomputable def c4919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4919tll c4919tlr
noncomputable def c4919trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cf03fc0cc030cf8f3efcfbc03
noncomputable def c4919trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3f0ffc3f0fccff
noncomputable def c4919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c4919trl c4919trr
noncomputable def c4919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4919tl c4919tr
noncomputable def c4919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4919t⟩
theorem c4919tll_closed : every (GhostNGram.checkLocal c4919M c4919S 1) c4919tll.values = true := by
  decide +kernel
theorem c4919tlr_closed : every (GhostNGram.checkLocal c4919M c4919S 1) c4919tlr.values = true := by
  decide +kernel
theorem c4919tl_closed : every (GhostNGram.checkLocal c4919M c4919S 1) c4919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4919tll c4919tlr (by decide +kernel) c4919tll_closed c4919tlr_closed
theorem c4919trl_closed : every (GhostNGram.checkLocal c4919M c4919S 1) c4919trl.values = true := by
  decide +kernel
theorem c4919trr_closed : every (GhostNGram.checkLocal c4919M c4919S 1) c4919trr.values = true := by
  decide +kernel
theorem c4919tr_closed : every (GhostNGram.checkLocal c4919M c4919S 1) c4919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c4919trl c4919trr (by decide +kernel) c4919trl_closed c4919trr_closed
theorem c4919t_closed : every (GhostNGram.checkLocal c4919M c4919S 1) c4919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4919tl c4919tr (by decide +kernel) c4919tl_closed c4919tr_closed
noncomputable def c4919 : VerifiedNonhalting4 := ⟨c4919M,
  GhostNGram.check_neverHalts c4919M c4919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4919t_closed)⟩
noncomputable def c4920M : Machine 4 := unpackMachine4 18367047377
noncomputable def c4920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80f10fc803ef030f0c00c03303033f0c
noncomputable def c4920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccff30ffc3ffc0c0c3f30cf3f
noncomputable def c4920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4920tl c4920tr
noncomputable def c4920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4920t⟩
theorem c4920tl_closed : every (GhostNGram.checkLocal c4920M c4920S 1) c4920tl.values = true := by
  decide +kernel
theorem c4920tr_closed : every (GhostNGram.checkLocal c4920M c4920S 1) c4920tr.values = true := by
  decide +kernel
theorem c4920t_closed : every (GhostNGram.checkLocal c4920M c4920S 1) c4920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4920tl c4920tr (by decide +kernel) c4920tl_closed c4920tr_closed
noncomputable def c4920 : VerifiedNonhalting4 := ⟨c4920M,
  GhostNGram.check_neverHalts c4920M c4920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4920t_closed)⟩
noncomputable def c4921M : Machine 4 := unpackMachine4 18306247397
noncomputable def c4921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc03f300fc0330fc0f10fc8c0c00c000cf030003
noncomputable def c4921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4921t⟩
theorem c4921t_closed : every (GhostNGram.checkLocal c4921M c4921S 1) c4921t.values = true := by
  decide +kernel
noncomputable def c4921 : VerifiedNonhalting4 := ⟨c4921M,
  GhostNGram.check_neverHalts c4921M c4921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4921t_closed)⟩
noncomputable def c4922M : Machine 4 := unpackMachine4 18306295437
noncomputable def c4922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfcf00f10cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c4922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff30fc03fc0ffcd0f34fcd0fcbfc3
noncomputable def c4922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4922tl c4922tr
noncomputable def c4922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4922t⟩
theorem c4922tl_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922tl.values = true := by
  decide +kernel
theorem c4922tr_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922tr.values = true := by
  decide +kernel
theorem c4922t_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4922tl c4922tr (by decide +kernel) c4922tl_closed c4922tr_closed
noncomputable def c4922 : VerifiedNonhalting4 := ⟨c4922M,
  GhostNGram.check_neverHalts c4922M c4922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4922t_closed)⟩
noncomputable def c4923M : Machine 4 := unpackMachine4 18306303437
noncomputable def c4923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c4923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c4923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4923tll c4923tlr
noncomputable def c4923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f2f334fcdff343f2
noncomputable def c4923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c4923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c4923trl c4923trr
noncomputable def c4923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4923tl c4923tr
noncomputable def c4923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4923t⟩
theorem c4923tll_closed : every (GhostNGram.checkLocal c4923M c4923S 1) c4923tll.values = true := by
  decide +kernel
theorem c4923tlr_closed : every (GhostNGram.checkLocal c4923M c4923S 1) c4923tlr.values = true := by
  decide +kernel
theorem c4923tl_closed : every (GhostNGram.checkLocal c4923M c4923S 1) c4923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4923tll c4923tlr (by decide +kernel) c4923tll_closed c4923tlr_closed
theorem c4923trl_closed : every (GhostNGram.checkLocal c4923M c4923S 1) c4923trl.values = true := by
  decide +kernel
theorem c4923trr_closed : every (GhostNGram.checkLocal c4923M c4923S 1) c4923trr.values = true := by
  decide +kernel
theorem c4923tr_closed : every (GhostNGram.checkLocal c4923M c4923S 1) c4923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c4923trl c4923trr (by decide +kernel) c4923trl_closed c4923trr_closed
theorem c4923t_closed : every (GhostNGram.checkLocal c4923M c4923S 1) c4923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4923tl c4923tr (by decide +kernel) c4923tl_closed c4923tr_closed
noncomputable def c4923 : VerifiedNonhalting4 := ⟨c4923M,
  GhostNGram.check_neverHalts c4923M c4923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4923t_closed)⟩
noncomputable def c4924M : Machine 4 := unpackMachine4 18306319437
noncomputable def c4924tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c4924tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f340f10cf0f3cfcf0ccd
noncomputable def c4924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c4924tll c4924tlr
noncomputable def c4924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fffc3f30cfc3fc0c3f2f00c303330fc3f
noncomputable def c4924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4924tl c4924tr
noncomputable def c4924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4924t⟩
theorem c4924tll_closed : every (GhostNGram.checkLocal c4924M c4924S 1) c4924tll.values = true := by
  decide +kernel
theorem c4924tlr_closed : every (GhostNGram.checkLocal c4924M c4924S 1) c4924tlr.values = true := by
  decide +kernel
theorem c4924tl_closed : every (GhostNGram.checkLocal c4924M c4924S 1) c4924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c4924tll c4924tlr (by decide +kernel) c4924tll_closed c4924tlr_closed
theorem c4924tr_closed : every (GhostNGram.checkLocal c4924M c4924S 1) c4924tr.values = true := by
  decide +kernel
theorem c4924t_closed : every (GhostNGram.checkLocal c4924M c4924S 1) c4924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4924tl c4924tr (by decide +kernel) c4924tl_closed c4924tr_closed
noncomputable def c4924 : VerifiedNonhalting4 := ⟨c4924M,
  GhostNGram.check_neverHalts c4924M c4924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4924t_closed)⟩
noncomputable def c4925M : Machine 4 := unpackMachine4 18306375437
noncomputable def c4925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc03f0ffcfd03c4cfd0fc8ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c4925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4925t⟩
theorem c4925t_closed : every (GhostNGram.checkLocal c4925M c4925S 1) c4925t.values = true := by
  decide +kernel
noncomputable def c4925 : VerifiedNonhalting4 := ⟨c4925M,
  GhostNGram.check_neverHalts c4925M c4925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4925t_closed)⟩
noncomputable def c4926M : Machine 4 := unpackMachine4 18306383437
noncomputable def c4926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f7c3c00c3c3030f00f1
noncomputable def c4926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffff43f2f00ccff
noncomputable def c4926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4926tl c4926tr
noncomputable def c4926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4926t⟩
theorem c4926tl_closed : every (GhostNGram.checkLocal c4926M c4926S 1) c4926tl.values = true := by
  decide +kernel
theorem c4926tr_closed : every (GhostNGram.checkLocal c4926M c4926S 1) c4926tr.values = true := by
  decide +kernel
theorem c4926t_closed : every (GhostNGram.checkLocal c4926M c4926S 1) c4926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4926tl c4926tr (by decide +kernel) c4926tl_closed c4926tr_closed
noncomputable def c4926 : VerifiedNonhalting4 := ⟨c4926M,
  GhostNGram.check_neverHalts c4926M c4926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4926t_closed)⟩
noncomputable def c4927M : Machine 4 := unpackMachine4 18306399437
noncomputable def c4927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcfff3f40f133f4c3c00c3c30f0f03f2
noncomputable def c4927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4927t⟩
theorem c4927t_closed : every (GhostNGram.checkLocal c4927M c4927S 1) c4927t.values = true := by
  decide +kernel
noncomputable def c4927 : VerifiedNonhalting4 := ⟨c4927M,
  GhostNGram.check_neverHalts c4927M c4927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4927t_closed)⟩
noncomputable def c4928M : Machine 4 := unpackMachine4 18309447457
noncomputable def c4928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3103c70f130f3c3c00c003cc0f0c31
noncomputable def c4928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccffc338cce3fcbff2033bcce
noncomputable def c4928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4928tl c4928tr
noncomputable def c4928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4928t⟩
theorem c4928tl_closed : every (GhostNGram.checkLocal c4928M c4928S 1) c4928tl.values = true := by
  decide +kernel
theorem c4928tr_closed : every (GhostNGram.checkLocal c4928M c4928S 1) c4928tr.values = true := by
  decide +kernel
theorem c4928t_closed : every (GhostNGram.checkLocal c4928M c4928S 1) c4928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4928tl c4928tr (by decide +kernel) c4928tl_closed c4928tr_closed
noncomputable def c4928 : VerifiedNonhalting4 := ⟨c4928M,
  GhostNGram.check_neverHalts c4928M c4928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4928t_closed)⟩
noncomputable def c4929M : Machine 4 := unpackMachine4 18325447457
noncomputable def c4929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23fc7ff133c7f3103c7cf1fcf033c3cf0c3c00c0330f0f3c31
noncomputable def c4929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff30fc03fc0cfcef3383ceff3bfc3
noncomputable def c4929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4929tl c4929tr
noncomputable def c4929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4929t⟩
theorem c4929tl_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929tl.values = true := by
  decide +kernel
theorem c4929tr_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929tr.values = true := by
  decide +kernel
theorem c4929t_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4929tl c4929tr (by decide +kernel) c4929tl_closed c4929tr_closed
noncomputable def c4929 : VerifiedNonhalting4 := ⟨c4929M,
  GhostNGram.check_neverHalts c4929M c4929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4929t_closed)⟩
noncomputable def c4930M : Machine 4 := unpackMachine4 18335047457
noncomputable def c4930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7f3cf0c433c00c0c3cf0f0f3c
noncomputable def c4930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef33bff133c7cf13fc43f2
noncomputable def c4930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4930tll c4930tlr
noncomputable def c4930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fffc3f30cfc3fc0ffcef00c303330fc3f
noncomputable def c4930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4930tl c4930tr
noncomputable def c4930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4930t⟩
theorem c4930tll_closed : every (GhostNGram.checkLocal c4930M c4930S 1) c4930tll.values = true := by
  decide +kernel
theorem c4930tlr_closed : every (GhostNGram.checkLocal c4930M c4930S 1) c4930tlr.values = true := by
  decide +kernel
theorem c4930tl_closed : every (GhostNGram.checkLocal c4930M c4930S 1) c4930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4930tll c4930tlr (by decide +kernel) c4930tll_closed c4930tlr_closed
theorem c4930tr_closed : every (GhostNGram.checkLocal c4930M c4930S 1) c4930tr.values = true := by
  decide +kernel
theorem c4930t_closed : every (GhostNGram.checkLocal c4930M c4930S 1) c4930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4930tl c4930tr (by decide +kernel) c4930tl_closed c4930tr_closed
noncomputable def c4930 : VerifiedNonhalting4 := ⟨c4930M,
  GhostNGram.check_neverHalts c4930M c4930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4930t_closed)⟩
noncomputable def c4931M : Machine 4 := unpackMachine4 18341447457
noncomputable def c4931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fccfef3fbc03f0c40f100c0c3cf0f03f2
noncomputable def c4931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4931t⟩
theorem c4931t_closed : every (GhostNGram.checkLocal c4931M c4931S 1) c4931t.values = true := by
  decide +kernel
noncomputable def c4931 : VerifiedNonhalting4 := ⟨c4931M,
  GhostNGram.check_neverHalts c4931M c4931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4931t_closed)⟩
noncomputable def c4932M : Machine 4 := unpackMachine4 18367047457
noncomputable def c4932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcff33f80f10fcbc3c00c0c3cf0c7cfe
noncomputable def c4932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4932t⟩
theorem c4932t_closed : every (GhostNGram.checkLocal c4932M c4932S 1) c4932t.values = true := by
  decide +kernel
noncomputable def c4932 : VerifiedNonhalting4 := ⟨c4932M,
  GhostNGram.check_neverHalts c4932M c4932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4932t_closed)⟩
noncomputable def c4933M : Machine 4 := unpackMachine4 18306247537
noncomputable def c4933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c03f030f00fc
noncomputable def c4933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc0303c43f10fcbc3f
noncomputable def c4933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4933tl c4933tr
noncomputable def c4933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4933t⟩
theorem c4933tl_closed : every (GhostNGram.checkLocal c4933M c4933S 1) c4933tl.values = true := by
  decide +kernel
theorem c4933tr_closed : every (GhostNGram.checkLocal c4933M c4933S 1) c4933tr.values = true := by
  decide +kernel
theorem c4933t_closed : every (GhostNGram.checkLocal c4933M c4933S 1) c4933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4933tl c4933tr (by decide +kernel) c4933tl_closed c4933tr_closed
noncomputable def c4933 : VerifiedNonhalting4 := ⟨c4933M,
  GhostNGram.check_neverHalts c4933M c4933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4933t_closed)⟩
noncomputable def c4934M : Machine 4 := unpackMachine4 18306263557
noncomputable def c4934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c0c3cf0f30f1
noncomputable def c4934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3fcfc8ff203cb0f20fcbff2
noncomputable def c4934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4934tl c4934tr
noncomputable def c4934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4934t⟩
theorem c4934tl_closed : every (GhostNGram.checkLocal c4934M c4934S 1) c4934tl.values = true := by
  decide +kernel
theorem c4934tr_closed : every (GhostNGram.checkLocal c4934M c4934S 1) c4934tr.values = true := by
  decide +kernel
theorem c4934t_closed : every (GhostNGram.checkLocal c4934M c4934S 1) c4934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4934tl c4934tr (by decide +kernel) c4934tl_closed c4934tr_closed
noncomputable def c4934 : VerifiedNonhalting4 := ⟨c4934M,
  GhostNGram.check_neverHalts c4934M c4934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4934t_closed)⟩
noncomputable def c4935M : Machine 4 := unpackMachine4 18306295557
noncomputable def c4935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3cf3f3c03c7c3c00c033030f033c
noncomputable def c4935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3ffcfff03f3343f2f00fcc3
noncomputable def c4935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4935tl c4935tr
noncomputable def c4935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4935t⟩
theorem c4935tl_closed : every (GhostNGram.checkLocal c4935M c4935S 1) c4935tl.values = true := by
  decide +kernel
theorem c4935tr_closed : every (GhostNGram.checkLocal c4935M c4935S 1) c4935tr.values = true := by
  decide +kernel
theorem c4935t_closed : every (GhostNGram.checkLocal c4935M c4935S 1) c4935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4935tl c4935tr (by decide +kernel) c4935tl_closed c4935tr_closed
noncomputable def c4935 : VerifiedNonhalting4 := ⟨c4935M,
  GhostNGram.check_neverHalts c4935M c4935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4935t_closed)⟩
noncomputable def c4936M : Machine 4 := unpackMachine4 18306303557
noncomputable def c4936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30d3c34c0d03c400df037f3c00c7c3c00c0c3c3cf0331
noncomputable def c4936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3f33ffc3ff30cc3f3cfc3f2f00fccd0334ccd03cbf03
noncomputable def c4936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4936tl c4936tr
noncomputable def c4936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4936t⟩
theorem c4936tl_closed : every (GhostNGram.checkLocal c4936M c4936S 1) c4936tl.values = true := by
  decide +kernel
theorem c4936tr_closed : every (GhostNGram.checkLocal c4936M c4936S 1) c4936tr.values = true := by
  decide +kernel
theorem c4936t_closed : every (GhostNGram.checkLocal c4936M c4936S 1) c4936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4936tl c4936tr (by decide +kernel) c4936tl_closed c4936tr_closed
noncomputable def c4936 : VerifiedNonhalting4 := ⟨c4936M,
  GhostNGram.check_neverHalts c4936M c4936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4936t_closed)⟩
noncomputable def c4937M : Machine 4 := unpackMachine4 18306319557
noncomputable def c4937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f10334ccd0cf0f3c00c0c3cf0f3f3c
noncomputable def c4937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33f3cfff3f330fcc3f00c303fc0fc3f
noncomputable def c4937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4937tl c4937tr
noncomputable def c4937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4937t⟩
theorem c4937tl_closed : every (GhostNGram.checkLocal c4937M c4937S 1) c4937tl.values = true := by
  decide +kernel
theorem c4937tr_closed : every (GhostNGram.checkLocal c4937M c4937S 1) c4937tr.values = true := by
  decide +kernel
theorem c4937t_closed : every (GhostNGram.checkLocal c4937M c4937S 1) c4937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4937tl c4937tr (by decide +kernel) c4937tl_closed c4937tr_closed
noncomputable def c4937 : VerifiedNonhalting4 := ⟨c4937M,
  GhostNGram.check_neverHalts c4937M c4937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4937t_closed)⟩
noncomputable def c4938M : Machine 4 := unpackMachine4 18306335557
noncomputable def c4938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffcfd0fcbc0303c40fd00c0c3cf0f0cfd
noncomputable def c4938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4938t⟩
theorem c4938t_closed : every (GhostNGram.checkLocal c4938M c4938S 1) c4938t.values = true := by
  decide +kernel
noncomputable def c4938 : VerifiedNonhalting4 := ⟨c4938M,
  GhostNGram.check_neverHalts c4938M c4938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4938t_closed)⟩
noncomputable def c4939M : Machine 4 := unpackMachine4 18306359557
noncomputable def c4939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcbc0330fc0fd33f7c3c00c0c3c03c7cfd
noncomputable def c4939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4939t⟩
theorem c4939t_closed : every (GhostNGram.checkLocal c4939M c4939S 1) c4939t.values = true := by
  decide +kernel
noncomputable def c4939 : VerifiedNonhalting4 := ⟨c4939M,
  GhostNGram.check_neverHalts c4939M c4939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4939t_closed)⟩
noncomputable def c4940M : Machine 4 := unpackMachine4 18306375557
noncomputable def c4940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f7ffc03c43f1f0f03fc00c03f030f0ffc
noncomputable def c4940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fcbc030ff4ffdfff7c3f
noncomputable def c4940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4940tl c4940tr
noncomputable def c4940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4940t⟩
theorem c4940tl_closed : every (GhostNGram.checkLocal c4940M c4940S 1) c4940tl.values = true := by
  decide +kernel
theorem c4940tr_closed : every (GhostNGram.checkLocal c4940M c4940S 1) c4940tr.values = true := by
  decide +kernel
theorem c4940t_closed : every (GhostNGram.checkLocal c4940M c4940S 1) c4940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4940tl c4940tr (by decide +kernel) c4940tl_closed c4940tr_closed
noncomputable def c4940 : VerifiedNonhalting4 := ⟨c4940M,
  GhostNGram.check_neverHalts c4940M c4940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4940t_closed)⟩
noncomputable def c4941M : Machine 4 := unpackMachine4 18306383557
noncomputable def c4941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f40f100c0c3cf0f03f1
noncomputable def c4941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffff43f2f00ccff
noncomputable def c4941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4941tl c4941tr
noncomputable def c4941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4941t⟩
theorem c4941tl_closed : every (GhostNGram.checkLocal c4941M c4941S 1) c4941tl.values = true := by
  decide +kernel
theorem c4941tr_closed : every (GhostNGram.checkLocal c4941M c4941S 1) c4941tr.values = true := by
  decide +kernel
theorem c4941t_closed : every (GhostNGram.checkLocal c4941M c4941S 1) c4941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4941tl c4941tr (by decide +kernel) c4941tl_closed c4941tr_closed
noncomputable def c4941 : VerifiedNonhalting4 := ⟨c4941M,
  GhostNGram.check_neverHalts c4941M c4941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4941t_closed)⟩
noncomputable def c4942M : Machine 4 := unpackMachine4 18306399557
noncomputable def c4942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0fc80f103f4cfdf0f0f3c00c033030f3f3c
noncomputable def c4942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c4942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4942tl c4942tr
noncomputable def c4942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4942t⟩
theorem c4942tl_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tl.values = true := by
  decide +kernel
theorem c4942tr_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tr.values = true := by
  decide +kernel
theorem c4942t_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4942tl c4942tr (by decide +kernel) c4942tl_closed c4942tr_closed
noncomputable def c4942 : VerifiedNonhalting4 := ⟨c4942M,
  GhostNGram.check_neverHalts c4942M c4942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4942t_closed)⟩
noncomputable def c4943M : Machine 4 := unpackMachine4 18325447577
noncomputable def c4943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbf3c03c40f2f0f033c00c033030f0f3c
noncomputable def c4943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3f3cfff3ffc0fcc3333bccef00cc3f
noncomputable def c4943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c4943tl c4943tr
noncomputable def c4943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4943t⟩
theorem c4943tl_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943tl.values = true := by
  decide +kernel
theorem c4943tr_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943tr.values = true := by
  decide +kernel
theorem c4943t_closed : every (GhostNGram.checkLocal c4943M c4943S 1) c4943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c4943tl c4943tr (by decide +kernel) c4943tl_closed c4943tr_closed
noncomputable def c4943 : VerifiedNonhalting4 := ⟨c4943M,
  GhostNGram.check_neverHalts c4943M c4943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4943t_closed)⟩
noncomputable def c4944M : Machine 4 := unpackMachine4 18335047577
noncomputable def c4944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce33380f103c83f20cf0f3c00c0c3cf0f3f3c
noncomputable def c4944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f33ffc3f0cfcf3f330fcc3f00c303fc0cc3f
noncomputable def c4944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4944tl c4944tr
noncomputable def c4944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4944t⟩
theorem c4944tl_closed : every (GhostNGram.checkLocal c4944M c4944S 1) c4944tl.values = true := by
  decide +kernel
theorem c4944tr_closed : every (GhostNGram.checkLocal c4944M c4944S 1) c4944tr.values = true := by
  decide +kernel
theorem c4944t_closed : every (GhostNGram.checkLocal c4944M c4944S 1) c4944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4944tl c4944tr (by decide +kernel) c4944tl_closed c4944tr_closed
noncomputable def c4944 : VerifiedNonhalting4 := ⟨c4944M,
  GhostNGram.check_neverHalts c4944M c4944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4944t_closed)⟩
noncomputable def c4945M : Machine 4 := unpackMachine4 18357447577
noncomputable def c4945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f203fbffc03c43f1f0f03fc00c03f030f0ffc
noncomputable def c4945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc03f3f83fe3ffbc3f
noncomputable def c4945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4945tl c4945tr
noncomputable def c4945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4945t⟩
theorem c4945tl_closed : every (GhostNGram.checkLocal c4945M c4945S 1) c4945tl.values = true := by
  decide +kernel
theorem c4945tr_closed : every (GhostNGram.checkLocal c4945M c4945S 1) c4945tr.values = true := by
  decide +kernel
theorem c4945t_closed : every (GhostNGram.checkLocal c4945M c4945S 1) c4945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4945tl c4945tr (by decide +kernel) c4945tl_closed c4945tr_closed
noncomputable def c4945 : VerifiedNonhalting4 := ⟨c4945M,
  GhostNGram.check_neverHalts c4945M c4945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4945t_closed)⟩
noncomputable def c4946M : Machine 4 := unpackMachine4 18367047577
noncomputable def c4946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f80f10fc80fef0f0f3c00c033030f3f3c
noncomputable def c4946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c4946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4946tl c4946tr
noncomputable def c4946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4946t⟩
theorem c4946tl_closed : every (GhostNGram.checkLocal c4946M c4946S 1) c4946tl.values = true := by
  decide +kernel
theorem c4946tr_closed : every (GhostNGram.checkLocal c4946M c4946S 1) c4946tr.values = true := by
  decide +kernel
theorem c4946t_closed : every (GhostNGram.checkLocal c4946M c4946S 1) c4946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4946tl c4946tr (by decide +kernel) c4946tl_closed c4946tr_closed
noncomputable def c4946 : VerifiedNonhalting4 := ⟨c4946M,
  GhostNGram.check_neverHalts c4946M c4946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4946t_closed)⟩
noncomputable def c4947M : Machine 4 := unpackMachine4 18306247597
noncomputable def c4947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ff0fc0ff03c43f200c0c3cf0f3c03
noncomputable def c4947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4947t⟩
theorem c4947t_closed : every (GhostNGram.checkLocal c4947M c4947S 1) c4947t.values = true := by
  decide +kernel
noncomputable def c4947 : VerifiedNonhalting4 := ⟨c4947M,
  GhostNGram.check_neverHalts c4947M c4947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4947t_closed)⟩
noncomputable def c4948M : Machine 4 := unpackMachine4 18370295257
noncomputable def c4948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303703103c7c0c00c000c3030031
noncomputable def c4948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0fc3f203c8cf2f3cbc03
noncomputable def c4948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4948tl c4948tr
noncomputable def c4948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4948t⟩
theorem c4948tl_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948tl.values = true := by
  decide +kernel
theorem c4948tr_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948tr.values = true := by
  decide +kernel
theorem c4948t_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4948tl c4948tr (by decide +kernel) c4948tl_closed c4948tr_closed
noncomputable def c4948 : VerifiedNonhalting4 := ⟨c4948M,
  GhostNGram.check_neverHalts c4948M c4948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4948t_closed)⟩
noncomputable def c4949M : Machine 4 := unpackMachine4 18370295277
noncomputable def c4949tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c43c0c003c40330000c030300f0c0300c
noncomputable def c4949tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c800cd300c8c30d3c034cc0d3f034f30d
noncomputable def c4949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c4949tll c4949tlr
noncomputable def c4949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcf33f0c3fcf03fcf30ffcc33f0ff30c3ccc0ff303cf00c03f2cc00ff003ff00ff0c3
noncomputable def c4949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c4949tl c4949tr
noncomputable def c4949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c4949t⟩
theorem c4949tll_closed : every (GhostNGram.checkLocal c4949M c4949S 2) c4949tll.values = true := by
  decide +kernel
theorem c4949tlr_closed : every (GhostNGram.checkLocal c4949M c4949S 2) c4949tlr.values = true := by
  decide +kernel
theorem c4949tl_closed : every (GhostNGram.checkLocal c4949M c4949S 2) c4949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c4949tll c4949tlr (by decide +kernel) c4949tll_closed c4949tlr_closed
theorem c4949tr_closed : every (GhostNGram.checkLocal c4949M c4949S 2) c4949tr.values = true := by
  decide +kernel
theorem c4949t_closed : every (GhostNGram.checkLocal c4949M c4949S 2) c4949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c4949tl c4949tr (by decide +kernel) c4949tl_closed c4949tr_closed
noncomputable def c4949 : VerifiedNonhalting4 := ⟨c4949M,
  GhostNGram.check_neverHalts c4949M c4949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4949t_closed)⟩
noncomputable def c4950M : Machine 4 := unpackMachine4 18370295337
noncomputable def c4950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffc0d0fcbc03f0300f100c000c3030c0d
noncomputable def c4950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4950t⟩
theorem c4950t_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950t.values = true := by
  decide +kernel
noncomputable def c4950 : VerifiedNonhalting4 := ⟨c4950M,
  GhostNGram.check_neverHalts c4950M c4950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4950t_closed)⟩
noncomputable def c4951M : Machine 4 := unpackMachine4 18370295357
noncomputable def c4951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3f0fcbc0d03cbc03003403103c4c0c00c000cf030c0d
noncomputable def c4951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4951t⟩
theorem c4951t_closed : every (GhostNGram.checkLocal c4951M c4951S 1) c4951t.values = true := by
  decide +kernel
noncomputable def c4951 : VerifiedNonhalting4 := ⟨c4951M,
  GhostNGram.check_neverHalts c4951M c4951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4951t_closed)⟩
noncomputable def c4952M : Machine 4 := unpackMachine4 18370295397
noncomputable def c4952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c400d3037c0c00c000c3030031
noncomputable def c4952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc030fc8003300c03f
noncomputable def c4952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4952tl c4952tr
noncomputable def c4952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4952t⟩
theorem c4952tl_closed : every (GhostNGram.checkLocal c4952M c4952S 1) c4952tl.values = true := by
  decide +kernel
theorem c4952tr_closed : every (GhostNGram.checkLocal c4952M c4952S 1) c4952tr.values = true := by
  decide +kernel
theorem c4952t_closed : every (GhostNGram.checkLocal c4952M c4952S 1) c4952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4952tl c4952tr (by decide +kernel) c4952tl_closed c4952tr_closed
noncomputable def c4952 : VerifiedNonhalting4 := ⟨c4952M,
  GhostNGram.check_neverHalts c4952M c4952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4952t_closed)⟩
noncomputable def c4953M : Machine 4 := unpackMachine4 18370295437
noncomputable def c4953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c4953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dfcf00f1303433c00f0c3cf0f0f3c
noncomputable def c4953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c4953tll c4953tlr
noncomputable def c4953trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033f37fcd0fcbccdfc340cd33343cd
noncomputable def c4953trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff30ffc3f0fccff
noncomputable def c4953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c4953trl c4953trr
noncomputable def c4953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4953tl c4953tr
noncomputable def c4953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4953t⟩
theorem c4953tll_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953tll.values = true := by
  decide +kernel
theorem c4953tlr_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953tlr.values = true := by
  decide +kernel
theorem c4953tl_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c4953tll c4953tlr (by decide +kernel) c4953tll_closed c4953tlr_closed
theorem c4953trl_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953trl.values = true := by
  decide +kernel
theorem c4953trr_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953trr.values = true := by
  decide +kernel
theorem c4953tr_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c4953trl c4953trr (by decide +kernel) c4953trl_closed c4953trr_closed
theorem c4953t_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4953tl c4953tr (by decide +kernel) c4953tl_closed c4953tr_closed
noncomputable def c4953 : VerifiedNonhalting4 := ⟨c4953M,
  GhostNGram.check_neverHalts c4953M c4953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4953t_closed)⟩
noncomputable def c4954M : Machine 4 := unpackMachine4 18370295477
noncomputable def c4954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f230cbc32f00c0f13034c3c00c003cf0f3c0d
noncomputable def c4954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4954t⟩
theorem c4954t_closed : every (GhostNGram.checkLocal c4954M c4954S 1) c4954t.values = true := by
  decide +kernel
noncomputable def c4954 : VerifiedNonhalting4 := ⟨c4954M,
  GhostNGram.check_neverHalts c4954M c4954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4954t_closed)⟩
noncomputable def c4955M : Machine 4 := unpackMachine4 18370295497
noncomputable def c4955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fcc03f0343f2f00c0f10034c3c00c003cf0f0c0d
noncomputable def c4955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4955t⟩
theorem c4955t_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955t.values = true := by
  decide +kernel
noncomputable def c4955 : VerifiedNonhalting4 := ⟨c4955M,
  GhostNGram.check_neverHalts c4955M c4955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4955t_closed)⟩
noncomputable def c4956M : Machine 4 := unpackMachine4 18370295537
noncomputable def c4956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c00f00fc3c3c
noncomputable def c4956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff0343f203c43f13037c03
noncomputable def c4956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4956tl c4956tr
noncomputable def c4956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4956t⟩
theorem c4956tl_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956tl.values = true := by
  decide +kernel
theorem c4956tr_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956tr.values = true := by
  decide +kernel
theorem c4956t_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4956tl c4956tr (by decide +kernel) c4956tl_closed c4956tr_closed
noncomputable def c4956 : VerifiedNonhalting4 := ⟨c4956M,
  GhostNGram.check_neverHalts c4956M c4956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4956t_closed)⟩
noncomputable def c4957M : Machine 4 := unpackMachine4 18370295557
noncomputable def c4957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df034f3cfcf00f130f3c3c00c033000f033c
noncomputable def c4957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f33fff03f30fc3ff3343f2fc340cd3337c03
noncomputable def c4957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4957tl c4957tr
noncomputable def c4957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4957t⟩
theorem c4957tl_closed : every (GhostNGram.checkLocal c4957M c4957S 1) c4957tl.values = true := by
  decide +kernel
theorem c4957tr_closed : every (GhostNGram.checkLocal c4957M c4957S 1) c4957tr.values = true := by
  decide +kernel
theorem c4957t_closed : every (GhostNGram.checkLocal c4957M c4957S 1) c4957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4957tl c4957tr (by decide +kernel) c4957tl_closed c4957tr_closed
noncomputable def c4957 : VerifiedNonhalting4 := ⟨c4957M,
  GhostNGram.check_neverHalts c4957M c4957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4957t_closed)⟩
noncomputable def c4958M : Machine 4 := unpackMachine4 18370295597
noncomputable def c4958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d03c8c0df034f0df0f033100c003c30f00f1
noncomputable def c4958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcf3ffcfc0fff30cc3ff00ff03030fc3f
noncomputable def c4958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4958tl c4958tr
noncomputable def c4958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4958t⟩
theorem c4958tl_closed : every (GhostNGram.checkLocal c4958M c4958S 1) c4958tl.values = true := by
  decide +kernel
theorem c4958tr_closed : every (GhostNGram.checkLocal c4958M c4958S 1) c4958tr.values = true := by
  decide +kernel
theorem c4958t_closed : every (GhostNGram.checkLocal c4958M c4958S 1) c4958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4958tl c4958tr (by decide +kernel) c4958tl_closed c4958tr_closed
noncomputable def c4958 : VerifiedNonhalting4 := ⟨c4958M,
  GhostNGram.check_neverHalts c4958M c4958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4958t_closed)⟩
noncomputable def c4959M : Machine 4 := unpackMachine4 18370303217
noncomputable def c4959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcbc0330fcc0df0340f100c003100340f2
noncomputable def c4959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4959t⟩
theorem c4959t_closed : every (GhostNGram.checkLocal c4959M c4959S 1) c4959t.values = true := by
  decide +kernel
noncomputable def c4959 : VerifiedNonhalting4 := ⟨c4959M,
  GhostNGram.check_neverHalts c4959M c4959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4959t_closed)⟩
noncomputable def c4960M : Machine 4 := unpackMachine4 18370319217
noncomputable def c4960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3ff00c003300c03f03c8c0df0340f100c003100343f2
noncomputable def c4960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4960t⟩
theorem c4960t_closed : every (GhostNGram.checkLocal c4960M c4960S 1) c4960t.values = true := by
  decide +kernel
noncomputable def c4960 : VerifiedNonhalting4 := ⟨c4960M,
  GhostNGram.check_neverHalts c4960M c4960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4960t_closed)⟩
noncomputable def c4961M : Machine 4 := unpackMachine4 18370335277
noncomputable def c4961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd00f703d30f7c0c03c7c3000c0c3030330f1
noncomputable def c4961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300fc03f0ff3f23fcb03233f7cfd0fcbff2
noncomputable def c4961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4961tl c4961tr
noncomputable def c4961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4961t⟩
theorem c4961tl_closed : every (GhostNGram.checkLocal c4961M c4961S 1) c4961tl.values = true := by
  decide +kernel
theorem c4961tr_closed : every (GhostNGram.checkLocal c4961M c4961S 1) c4961tr.values = true := by
  decide +kernel
theorem c4961t_closed : every (GhostNGram.checkLocal c4961M c4961S 1) c4961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4961tl c4961tr (by decide +kernel) c4961tl_closed c4961tr_closed
noncomputable def c4961 : VerifiedNonhalting4 := ⟨c4961M,
  GhostNGram.check_neverHalts c4961M c4961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4961t_closed)⟩
noncomputable def c4962M : Machine 4 := unpackMachine4 18370335337
noncomputable def c4962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0fc8cfdf3f7c0330f7c0c03c400c00c3c303033c3d
noncomputable def c4962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4962t⟩
theorem c4962t_closed : every (GhostNGram.checkLocal c4962M c4962S 1) c4962t.values = true := by
  decide +kernel
noncomputable def c4962 : VerifiedNonhalting4 := ⟨c4962M,
  GhostNGram.check_neverHalts c4962M c4962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4962t_closed)⟩
noncomputable def c4963M : Machine 4 := unpackMachine4 18370335477
noncomputable def c4963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f2f3f7c32f00cc3df0f7c3c00c3c3003c4cfd
noncomputable def c4963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4963t⟩
theorem c4963t_closed : every (GhostNGram.checkLocal c4963M c4963S 1) c4963t.values = true := by
  decide +kernel
noncomputable def c4963 : VerifiedNonhalting4 := ⟨c4963M,
  GhostNGram.check_neverHalts c4963M c4963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4963t_closed)⟩
noncomputable def c4964M : Machine 4 := unpackMachine4 18370335537
noncomputable def c4964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fcbc03f0f4cfdf3f7c3f
noncomputable def c4964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4964tl c4964tr
noncomputable def c4964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4964t⟩
theorem c4964tl_closed : every (GhostNGram.checkLocal c4964M c4964S 1) c4964tl.values = true := by
  decide +kernel
theorem c4964tr_closed : every (GhostNGram.checkLocal c4964M c4964S 1) c4964tr.values = true := by
  decide +kernel
theorem c4964t_closed : every (GhostNGram.checkLocal c4964M c4964S 1) c4964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4964tl c4964tr (by decide +kernel) c4964tl_closed c4964tr_closed
noncomputable def c4964 : VerifiedNonhalting4 := ⟨c4964M,
  GhostNGram.check_neverHalts c4964M c4964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4964t_closed)⟩
noncomputable def c4965M : Machine 4 := unpackMachine4 18370375237
noncomputable def c4965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c40cc00c000cc0330cc
noncomputable def c4965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fcff2f0f43f2cfcbff2
noncomputable def c4965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4965tl c4965tr
noncomputable def c4965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4965t⟩
theorem c4965tl_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965tl.values = true := by
  decide +kernel
theorem c4965tr_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965tr.values = true := by
  decide +kernel
theorem c4965t_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4965tl c4965tr (by decide +kernel) c4965tl_closed c4965tr_closed
noncomputable def c4965 : VerifiedNonhalting4 := ⟨c4965M,
  GhostNGram.check_neverHalts c4965M c4965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4965t_closed)⟩
noncomputable def c4966M : Machine 4 := unpackMachine4 18370375257
noncomputable def c4966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf40f10fc4fccf3303ccff300cc3fc3ff0f3c003003c0cf00fc0ccc
noncomputable def c4966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fc3f2f00ccff3ff43fdcff40fd30f7c3dc3f7ffd
noncomputable def c4966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c4966tl c4966tr
noncomputable def c4966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4966t⟩
theorem c4966tl_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966tl.values = true := by
  decide +kernel
theorem c4966tr_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966tr.values = true := by
  decide +kernel
theorem c4966t_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c4966tl c4966tr (by decide +kernel) c4966tl_closed c4966tr_closed
noncomputable def c4966 : VerifiedNonhalting4 := ⟨c4966M,
  GhostNGram.check_neverHalts c4966M c4966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4966t_closed)⟩
noncomputable def c4967M : Machine 4 := unpackMachine4 18370375297
noncomputable def c4967tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x238882dbc2c04a20b6f0b1f8882dbc2c7ae20b6f0b2388edbbc2c01de0b6f0b22b882dbc2c04a3b6ef0b1eb8edbbc2c8ae3b6ef0b00006dbb91c000000006000006db518001dfb6ef0b1f88edbbc2c
noncomputable def c4967tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7e220b6db8238882db6e08ae20b6db8007782db6e07ae20b6db8012882db6e08e23b6edb80128edbb6e07e23b6edb81eb8edbb6e00001b6edb20077edbb6e08ae3b6edb8000382db6e0
noncomputable def c4967tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940686396) c4967tlll c4967tllr
noncomputable def c4967tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c70ddb771651c376ddc50024ddb7716515b76ddc5c456ddb7714efc376ddc53bd6ddb7714003b76ddbd000f6db76f40005b6da9d0000da8ca04000376d28101de00236b5715b76ddc5
noncomputable def c4967tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc456005b71407c0016dc55c56005b71711c5b6ddc53bd6005b7165158016dc55c716db77140095b6ddc53bf16db7716515db6ddc53bd76db7715715db6ddc5c4576db771651c5b6ddc5
noncomputable def c4967tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374828674501) c4967tlrl c4967tlrr
noncomputable def c4967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4967tll c4967tlr
noncomputable def c4967trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf6db5e5cf888000b23000eda8de5c077edb558f000e000de5c003b76d7973bd6000100c00054653820001b694e0b11c0016dc55c70005b71651c0016dc500000194e08077800058f
noncomputable def c4967trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bd76db635deb88000b5b8e220b6d6dc12882db5b77e220b6d6dcef5b76d8d77ae20b6d6de388edbb5b701de0b6d6dc128edbb5b77ae3b6ed6de2b8edbb5b77e23b6ed6de2b882db5b7
noncomputable def c4967trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32193099191) c4967trll c4967trlr
noncomputable def c4967trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bd76db63bd715db6d8ef9470ddb63bcefc376d8ef5c70ddb63bf11c376d8efc456ddb63bd715b76d8ef9456ddb63bc07c00088ef7e220002d6e3888000b5b3bd6ddb63bc009376d8ef
noncomputable def c4967trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9470005a3bf11c00168ef3bf0005a3be51580168efc456005a3bd71c00168ef3bd6005a3be51c5b6d8efc4716db63bcefc5b6d8efc4576db63bc0095b6d8ef5c716db63bd71580168ef
noncomputable def c4967trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548487870703) c4967trrl c4967trrr
noncomputable def c4967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988553563) c4967trl c4967trr
noncomputable def c4967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029718502853) c4967tl c4967tr
noncomputable def c4967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16dedbb002db6d6db6b76d0010da8c0018000), (unpackWindows 18 3 5 0x311c4a385c7077e007c00128e22fc44128c5717ae203bf115ca2b5c5677ac0038000), c4967t⟩
theorem c4967tlll_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967tlll.values = true := by
  decide +kernel
theorem c4967tllr_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967tllr.values = true := by
  decide +kernel
theorem c4967tll_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940686396) c4967tlll c4967tllr (by decide +kernel) c4967tlll_closed c4967tllr_closed
theorem c4967tlrl_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967tlrl.values = true := by
  decide +kernel
theorem c4967tlrr_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967tlrr.values = true := by
  decide +kernel
theorem c4967tlr_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374828674501) c4967tlrl c4967tlrr (by decide +kernel) c4967tlrl_closed c4967tlrr_closed
theorem c4967tl_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4967tll c4967tlr (by decide +kernel) c4967tll_closed c4967tlr_closed
theorem c4967trll_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967trll.values = true := by
  decide +kernel
theorem c4967trlr_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967trlr.values = true := by
  decide +kernel
theorem c4967trl_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32193099191) c4967trll c4967trlr (by decide +kernel) c4967trll_closed c4967trlr_closed
theorem c4967trrl_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967trrl.values = true := by
  decide +kernel
theorem c4967trrr_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967trrr.values = true := by
  decide +kernel
theorem c4967trr_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548487870703) c4967trrl c4967trrr (by decide +kernel) c4967trrl_closed c4967trrr_closed
theorem c4967tr_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988553563) c4967trl c4967trr (by decide +kernel) c4967trl_closed c4967trr_closed
theorem c4967t_closed : every (GhostNGram.checkLocal c4967M c4967S 2) c4967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029718502853) c4967tl c4967tr (by decide +kernel) c4967tl_closed c4967tr_closed
noncomputable def c4967 : VerifiedNonhalting4 := ⟨c4967M,
  GhostNGram.check_neverHalts c4967M c4967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4967t_closed)⟩
noncomputable def c4968M : Machine 4 := unpackMachine4 18370375337
noncomputable def c4968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330f0cfc300cc3033c0c00c0330003030c
noncomputable def c4968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f33fff03f30fc3ffcf43f230f7c3d3cf7c03
noncomputable def c4968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4968tl c4968tr
noncomputable def c4968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4968t⟩
theorem c4968tl_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968tl.values = true := by
  decide +kernel
theorem c4968tr_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968tr.values = true := by
  decide +kernel
theorem c4968t_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4968tl c4968tr (by decide +kernel) c4968tl_closed c4968tr_closed
noncomputable def c4968 : VerifiedNonhalting4 := ⟨c4968M,
  GhostNGram.check_neverHalts c4968M c4968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4968t_closed)⟩
noncomputable def c4969M : Machine 4 := unpackMachine4 18370375357
noncomputable def c4969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf7c3d0fc4c3d0cf7ccc0cc40cc00c00f033300f1
noncomputable def c4969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3fffc330fff030fcbc03f30fc3f
noncomputable def c4969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4969tl c4969tr
noncomputable def c4969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4969t⟩
theorem c4969tl_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969tl.values = true := by
  decide +kernel
theorem c4969tr_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969tr.values = true := by
  decide +kernel
theorem c4969t_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4969tl c4969tr (by decide +kernel) c4969tl_closed c4969tr_closed
noncomputable def c4969 : VerifiedNonhalting4 := ⟨c4969M,
  GhostNGram.check_neverHalts c4969M c4969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4969t_closed)⟩
noncomputable def c4970M : Machine 4 := unpackMachine4 18370375397
noncomputable def c4970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fcf40f20cf4c3df0f4f3d03c7ccc00c40cc00c00f033303f1
noncomputable def c4970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcfc3ff0ccc30c0ff03f30fc3f
noncomputable def c4970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4970tl c4970tr
noncomputable def c4970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4970t⟩
theorem c4970tl_closed : every (GhostNGram.checkLocal c4970M c4970S 1) c4970tl.values = true := by
  decide +kernel
theorem c4970tr_closed : every (GhostNGram.checkLocal c4970M c4970S 1) c4970tr.values = true := by
  decide +kernel
theorem c4970t_closed : every (GhostNGram.checkLocal c4970M c4970S 1) c4970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4970tl c4970tr (by decide +kernel) c4970tl_closed c4970tr_closed
noncomputable def c4970 : VerifiedNonhalting4 := ⟨c4970M,
  GhostNGram.check_neverHalts c4970M c4970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4970t_closed)⟩
noncomputable def c4971M : Machine 4 := unpackMachine4 18370375437
noncomputable def c4971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c4971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcbc03f0fccfd03c4c3df0f7cfd
noncomputable def c4971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4971tl c4971tr
noncomputable def c4971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4971t⟩
theorem c4971tl_closed : every (GhostNGram.checkLocal c4971M c4971S 1) c4971tl.values = true := by
  decide +kernel
theorem c4971tr_closed : every (GhostNGram.checkLocal c4971M c4971S 1) c4971tr.values = true := by
  decide +kernel
theorem c4971t_closed : every (GhostNGram.checkLocal c4971M c4971S 1) c4971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4971tl c4971tr (by decide +kernel) c4971tl_closed c4971tr_closed
noncomputable def c4971 : VerifiedNonhalting4 := ⟨c4971M,
  GhostNGram.check_neverHalts c4971M c4971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4971t_closed)⟩
noncomputable def c4972M : Machine 4 := unpackMachine4 18370375457
noncomputable def c4972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffc3d0fcbc03f3f00f100c00fc33f0c3d
noncomputable def c4972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4972t⟩
theorem c4972t_closed : every (GhostNGram.checkLocal c4972M c4972S 1) c4972t.values = true := by
  decide +kernel
noncomputable def c4972 : VerifiedNonhalting4 := ⟨c4972M,
  GhostNGram.check_neverHalts c4972M c4972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4972t_closed)⟩
noncomputable def c4973M : Machine 4 := unpackMachine4 18370375497
noncomputable def c4973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcbc0330fc0f130f4cfc00c00fcf3f3c3d
noncomputable def c4973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4973t⟩
theorem c4973t_closed : every (GhostNGram.checkLocal c4973M c4973S 1) c4973t.values = true := by
  decide +kernel
noncomputable def c4973 : VerifiedNonhalting4 := ⟨c4973M,
  GhostNGram.check_neverHalts c4973M c4973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4973t_closed)⟩
noncomputable def c4974M : Machine 4 := unpackMachine4 18370375537
noncomputable def c4974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f003f3cfc
noncomputable def c4974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc0330f7c3d0fcbc3f
noncomputable def c4974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4974tl c4974tr
noncomputable def c4974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4974t⟩
theorem c4974tl_closed : every (GhostNGram.checkLocal c4974M c4974S 1) c4974tl.values = true := by
  decide +kernel
theorem c4974tr_closed : every (GhostNGram.checkLocal c4974M c4974S 1) c4974tr.values = true := by
  decide +kernel
theorem c4974t_closed : every (GhostNGram.checkLocal c4974M c4974S 1) c4974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4974tl c4974tr (by decide +kernel) c4974tl_closed c4974tr_closed
noncomputable def c4974 : VerifiedNonhalting4 := ⟨c4974M,
  GhostNGram.check_neverHalts c4974M c4974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4974t_closed)⟩
noncomputable def c4975M : Machine 4 := unpackMachine4 18370375557
noncomputable def c4975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c4975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fcbc030ff4ffdfff7c3f
noncomputable def c4975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4975tl c4975tr
noncomputable def c4975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4975t⟩
theorem c4975tl_closed : every (GhostNGram.checkLocal c4975M c4975S 1) c4975tl.values = true := by
  decide +kernel
theorem c4975tr_closed : every (GhostNGram.checkLocal c4975M c4975S 1) c4975tr.values = true := by
  decide +kernel
theorem c4975t_closed : every (GhostNGram.checkLocal c4975M c4975S 1) c4975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4975tl c4975tr (by decide +kernel) c4975tl_closed c4975tr_closed
noncomputable def c4975 : VerifiedNonhalting4 := ⟨c4975M,
  GhostNGram.check_neverHalts c4975M c4975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4975t_closed)⟩
noncomputable def c4976M : Machine 4 := unpackMachine4 18370375597
noncomputable def c4976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2f00ff3df0f4f3d03c833103c4cfc00c00fcf3f0c3d
noncomputable def c4976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc3f3cfffc3f30c3c330fff3f
noncomputable def c4976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c4976tl c4976tr
noncomputable def c4976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4976t⟩
theorem c4976tl_closed : every (GhostNGram.checkLocal c4976M c4976S 1) c4976tl.values = true := by
  decide +kernel
theorem c4976tr_closed : every (GhostNGram.checkLocal c4976M c4976S 1) c4976tr.values = true := by
  decide +kernel
theorem c4976t_closed : every (GhostNGram.checkLocal c4976M c4976S 1) c4976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c4976tl c4976tr (by decide +kernel) c4976tl_closed c4976tr_closed
noncomputable def c4976 : VerifiedNonhalting4 := ⟨c4976M,
  GhostNGram.check_neverHalts c4976M c4976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4976t_closed)⟩
noncomputable def c4977M : Machine 4 := unpackMachine4 18370383217
noncomputable def c4977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4c3d00c00f10fc7c3d
noncomputable def c4977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffff43f2f00ccff
noncomputable def c4977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4977tl c4977tr
noncomputable def c4977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4977t⟩
theorem c4977tl_closed : every (GhostNGram.checkLocal c4977M c4977S 1) c4977tl.values = true := by
  decide +kernel
theorem c4977tr_closed : every (GhostNGram.checkLocal c4977M c4977S 1) c4977tr.values = true := by
  decide +kernel
theorem c4977t_closed : every (GhostNGram.checkLocal c4977M c4977S 1) c4977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4977tl c4977tr (by decide +kernel) c4977tl_closed c4977tr_closed
noncomputable def c4977 : VerifiedNonhalting4 := ⟨c4977M,
  GhostNGram.check_neverHalts c4977M c4977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4977t_closed)⟩
noncomputable def c4978M : Machine 4 := unpackMachine4 18370399217
noncomputable def c4978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ff0fc0fff0f43f200c00f130f7c03
noncomputable def c4978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4978t⟩
theorem c4978t_closed : every (GhostNGram.checkLocal c4978M c4978S 1) c4978t.values = true := by
  decide +kernel
noncomputable def c4978 : VerifiedNonhalting4 := ⟨c4978M,
  GhostNGram.check_neverHalts c4978M c4978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4978t_closed)⟩
noncomputable def c4979M : Machine 4 := unpackMachine4 18453447237
noncomputable def c4979tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c4979tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff133c7cf10fc7f0cf03030c3c300f1
noncomputable def c4979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c4979tll c4979tlr
noncomputable def c4979trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030f38fceff38f0e0fc8c0ef03bf0e
noncomputable def c4979trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff30ffc3f0fccff
noncomputable def c4979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c4979trl c4979trr
noncomputable def c4979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4979tl c4979tr
noncomputable def c4979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4979t⟩
theorem c4979tll_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979tll.values = true := by
  decide +kernel
theorem c4979tlr_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979tlr.values = true := by
  decide +kernel
theorem c4979tl_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c4979tll c4979tlr (by decide +kernel) c4979tll_closed c4979tlr_closed
theorem c4979trl_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979trl.values = true := by
  decide +kernel
theorem c4979trr_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979trr.values = true := by
  decide +kernel
theorem c4979tr_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c4979trl c4979trr (by decide +kernel) c4979trl_closed c4979trr_closed
theorem c4979t_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4979tl c4979tr (by decide +kernel) c4979tl_closed c4979tr_closed
noncomputable def c4979 : VerifiedNonhalting4 := ⟨c4979M,
  GhostNGram.check_neverHalts c4979M c4979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4979t_closed)⟩
noncomputable def c4980M : Machine 4 := unpackMachine4 18453447257
noncomputable def c4980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03103c7c0c00c000c3030031
noncomputable def c4980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc0ef3c83f2303bc03
noncomputable def c4980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4980tl c4980tr
noncomputable def c4980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4980t⟩
theorem c4980tl_closed : every (GhostNGram.checkLocal c4980M c4980S 1) c4980tl.values = true := by
  decide +kernel
theorem c4980tr_closed : every (GhostNGram.checkLocal c4980M c4980S 1) c4980tr.values = true := by
  decide +kernel
theorem c4980t_closed : every (GhostNGram.checkLocal c4980M c4980S 1) c4980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4980tl c4980tr (by decide +kernel) c4980tl_closed c4980tr_closed
noncomputable def c4980 : VerifiedNonhalting4 := ⟨c4980M,
  GhostNGram.check_neverHalts c4980M c4980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4980t_closed)⟩
noncomputable def c4981M : Machine 4 := unpackMachine4 18453447297
noncomputable def c4981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c8c32f0cbc0c00c000c30300f1
noncomputable def c4981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0ff003303bc0e000cc03
noncomputable def c4981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4981tl c4981tr
noncomputable def c4981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4981t⟩
theorem c4981tl_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981tl.values = true := by
  decide +kernel
theorem c4981tr_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981tr.values = true := by
  decide +kernel
theorem c4981t_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4981tl c4981tr (by decide +kernel) c4981tl_closed c4981tr_closed
noncomputable def c4981 : VerifiedNonhalting4 := ⟨c4981M,
  GhostNGram.check_neverHalts c4981M c4981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4981t_closed)⟩
noncomputable def c4982M : Machine 4 := unpackMachine4 18453447337
noncomputable def c4982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fcc0ef03bc03f0300f100c000c30303f2
noncomputable def c4982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4982t⟩
theorem c4982t_closed : every (GhostNGram.checkLocal c4982M c4982S 1) c4982t.values = true := by
  decide +kernel
noncomputable def c4982 : VerifiedNonhalting4 := ⟨c4982M,
  GhostNGram.check_neverHalts c4982M c4982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4982t_closed)⟩
noncomputable def c4983M : Machine 4 := unpackMachine4 18453447377
noncomputable def c4983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff300cc0ef03bc030fc80f100c8c0c00c000cf03000e
noncomputable def c4983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4983t⟩
theorem c4983t_closed : every (GhostNGram.checkLocal c4983M c4983S 1) c4983t.values = true := by
  decide +kernel
noncomputable def c4983 : VerifiedNonhalting4 := ⟨c4983M,
  GhostNGram.check_neverHalts c4983M c4983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4983t_closed)⟩
noncomputable def c4984M : Machine 4 := unpackMachine4 18453447397
noncomputable def c4984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380320fcbc0c00c000c30300f1
noncomputable def c4984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ffc03f038003300c03f
noncomputable def c4984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4984tl c4984tr
noncomputable def c4984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4984t⟩
theorem c4984tl_closed : every (GhostNGram.checkLocal c4984M c4984S 1) c4984tl.values = true := by
  decide +kernel
theorem c4984tr_closed : every (GhostNGram.checkLocal c4984M c4984S 1) c4984tr.values = true := by
  decide +kernel
theorem c4984t_closed : every (GhostNGram.checkLocal c4984M c4984S 1) c4984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4984tl c4984tr (by decide +kernel) c4984tl_closed c4984tr_closed
noncomputable def c4984 : VerifiedNonhalting4 := ⟨c4984M,
  GhostNGram.check_neverHalts c4984M c4984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4984t_closed)⟩
noncomputable def c4985M : Machine 4 := unpackMachine4 18453447457
noncomputable def c4985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc310cf0f3cfcf0c3c00c033000f3c3c
noncomputable def c4985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3fc7ff10fc8cf13cc7f3103c7cf1
noncomputable def c4985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c4985tll c4985tlr
noncomputable def c4985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030f38fceff38cce3c3bf0e033bcce
noncomputable def c4985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff30ffc3f0fccff
noncomputable def c4985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c4985trl c4985trr
noncomputable def c4985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4985tl c4985tr
noncomputable def c4985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4985t⟩
theorem c4985tll_closed : every (GhostNGram.checkLocal c4985M c4985S 1) c4985tll.values = true := by
  decide +kernel
theorem c4985tlr_closed : every (GhostNGram.checkLocal c4985M c4985S 1) c4985tlr.values = true := by
  decide +kernel
theorem c4985tl_closed : every (GhostNGram.checkLocal c4985M c4985S 1) c4985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c4985tll c4985tlr (by decide +kernel) c4985tll_closed c4985tlr_closed
theorem c4985trl_closed : every (GhostNGram.checkLocal c4985M c4985S 1) c4985trl.values = true := by
  decide +kernel
theorem c4985trr_closed : every (GhostNGram.checkLocal c4985M c4985S 1) c4985trr.values = true := by
  decide +kernel
theorem c4985tr_closed : every (GhostNGram.checkLocal c4985M c4985S 1) c4985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c4985trl c4985trr (by decide +kernel) c4985trl_closed c4985trr_closed
theorem c4985t_closed : every (GhostNGram.checkLocal c4985M c4985S 1) c4985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4985tl c4985tr (by decide +kernel) c4985tl_closed c4985tr_closed
noncomputable def c4985 : VerifiedNonhalting4 := ⟨c4985M,
  GhostNGram.check_neverHalts c4985M c4985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4985t_closed)⟩
noncomputable def c4986M : Machine 4 := unpackMachine4 18453447477
noncomputable def c4986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc0e0fc8c0ef00c0f130c8c3c00c003cf0f3c32
noncomputable def c4986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4986t⟩
theorem c4986t_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986t.values = true := by
  decide +kernel
noncomputable def c4986 : VerifiedNonhalting4 := ⟨c4986M,
  GhostNGram.check_neverHalts c4986M c4986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4986t_closed)⟩
noncomputable def c4987M : Machine 4 := unpackMachine4 18453447497
noncomputable def c4987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fcc03303bc0ef00c0f10fc8c3c00c003cf0f000e
noncomputable def c4987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4987t⟩
theorem c4987t_closed : every (GhostNGram.checkLocal c4987M c4987S 1) c4987t.values = true := by
  decide +kernel
noncomputable def c4987 : VerifiedNonhalting4 := ⟨c4987M,
  GhostNGram.check_neverHalts c4987M c4987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4987t_closed)⟩
noncomputable def c4988M : Machine 4 := unpackMachine4 18453447537
noncomputable def c4988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c00f00fc3c3c
noncomputable def c4988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff303bc0e03c43f10fcbc03
noncomputable def c4988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4988tl c4988tr
noncomputable def c4988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4988t⟩
theorem c4988tl_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988tl.values = true := by
  decide +kernel
theorem c4988tr_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988tr.values = true := by
  decide +kernel
theorem c4988t_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4988tl c4988tr (by decide +kernel) c4988tl_closed c4988tr_closed
noncomputable def c4988 : VerifiedNonhalting4 := ⟨c4988M,
  GhostNGram.check_neverHalts c4988M c4988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4988t_closed)⟩
noncomputable def c4989M : Machine 4 := unpackMachine4 18453447577
noncomputable def c4989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef0380f2fcf00f10fcbc3c0cf003c00c033030f0f3c
noncomputable def c4989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcfccff30ffc3f3cffc03fc0cccefc380cef33bcc3
noncomputable def c4989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c4989tl c4989tr
noncomputable def c4989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4989t⟩
theorem c4989tl_closed : every (GhostNGram.checkLocal c4989M c4989S 1) c4989tl.values = true := by
  decide +kernel
theorem c4989tr_closed : every (GhostNGram.checkLocal c4989M c4989S 1) c4989tr.values = true := by
  decide +kernel
theorem c4989t_closed : every (GhostNGram.checkLocal c4989M c4989S 1) c4989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c4989tl c4989tr (by decide +kernel) c4989tl_closed c4989tr_closed
noncomputable def c4989 : VerifiedNonhalting4 := ⟨c4989M,
  GhostNGram.check_neverHalts c4989M c4989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4989t_closed)⟩
noncomputable def c4990M : Machine 4 := unpackMachine4 18453447597
noncomputable def c4990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0e303bc0e0c380f10cc8c3c00c003cf0f03f2
noncomputable def c4990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcf3ffcfc0fff30cc3ffc0c0c3330fc3f
noncomputable def c4990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4990tl c4990tr
noncomputable def c4990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4990t⟩
theorem c4990tl_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990tl.values = true := by
  decide +kernel
theorem c4990tr_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990tr.values = true := by
  decide +kernel
theorem c4990t_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4990tl c4990tr (by decide +kernel) c4990tl_closed c4990tr_closed
noncomputable def c4990 : VerifiedNonhalting4 := ⟨c4990M,
  GhostNGram.check_neverHalts c4990M c4990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4990t_closed)⟩
noncomputable def c4991M : Machine 4 := unpackMachine4 18469471217
noncomputable def c4991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c4991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccffc0f8c3e3fcbff200fbc3e
noncomputable def c4991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4991tl c4991tr
noncomputable def c4991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4991t⟩
theorem c4991tl_closed : every (GhostNGram.checkLocal c4991M c4991S 1) c4991tl.values = true := by
  decide +kernel
theorem c4991tr_closed : every (GhostNGram.checkLocal c4991M c4991S 1) c4991tr.values = true := by
  decide +kernel
theorem c4991t_closed : every (GhostNGram.checkLocal c4991M c4991S 1) c4991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4991tl c4991tr (by decide +kernel) c4991tl_closed c4991tr_closed
noncomputable def c4991 : VerifiedNonhalting4 := ⟨c4991M,
  GhostNGram.check_neverHalts c4991M c4991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4991t_closed)⟩
noncomputable def c4992M : Machine 4 := unpackMachine4 18469503217
noncomputable def c4992tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c7cf000c3c30fcc3ff0
noncomputable def c4992tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37f0df03430d3c34ccd
noncomputable def c4992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4992tll c4992tlr
noncomputable def c4992trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3e0fc8c3ef0fbf3e
noncomputable def c4992trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c4992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c4992trl c4992trr
noncomputable def c4992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4992tl c4992tr
noncomputable def c4992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4992t⟩
theorem c4992tll_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992tll.values = true := by
  decide +kernel
theorem c4992tlr_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992tlr.values = true := by
  decide +kernel
theorem c4992tl_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4992tll c4992tlr (by decide +kernel) c4992tll_closed c4992tlr_closed
theorem c4992trl_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992trl.values = true := by
  decide +kernel
theorem c4992trr_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992trr.values = true := by
  decide +kernel
theorem c4992tr_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c4992trl c4992trr (by decide +kernel) c4992trl_closed c4992trr_closed
theorem c4992t_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4992tl c4992tr (by decide +kernel) c4992tl_closed c4992tr_closed
noncomputable def c4992 : VerifiedNonhalting4 := ⟨c4992M,
  GhostNGram.check_neverHalts c4992M c4992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4992t_closed)⟩
noncomputable def c4993M : Machine 4 := unpackMachine4 18469551217
noncomputable def c4993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fcc3ef0fbc0333f7cfd00c3c3003c43f2
noncomputable def c4993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4993t⟩
theorem c4993t_closed : every (GhostNGram.checkLocal c4993M c4993S 1) c4993t.values = true := by
  decide +kernel
noncomputable def c4993 : VerifiedNonhalting4 := ⟨c4993M,
  GhostNGram.check_neverHalts c4993M c4993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4993t_closed)⟩
noncomputable def c4994M : Machine 4 := unpackMachine4 18469583217
noncomputable def c4994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43f100c3c3003c4cfd
noncomputable def c4994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f30fbc3ef00ccff
noncomputable def c4994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4994tl c4994tr
noncomputable def c4994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4994t⟩
theorem c4994tl_closed : every (GhostNGram.checkLocal c4994M c4994S 1) c4994tl.values = true := by
  decide +kernel
theorem c4994tr_closed : every (GhostNGram.checkLocal c4994M c4994S 1) c4994tr.values = true := by
  decide +kernel
theorem c4994t_closed : every (GhostNGram.checkLocal c4994M c4994S 1) c4994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4994tl c4994tr (by decide +kernel) c4994tl_closed c4994tr_closed
noncomputable def c4994 : VerifiedNonhalting4 := ⟨c4994M,
  GhostNGram.check_neverHalts c4994M c4994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4994t_closed)⟩
noncomputable def c4995M : Machine 4 := unpackMachine4 18485447237
noncomputable def c4995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c40cc00c000cc0330cc
noncomputable def c4995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fcc3ecfc8ff2ffcbc3e
noncomputable def c4995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4995tl c4995tr
noncomputable def c4995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4995t⟩
theorem c4995tl_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995tl.values = true := by
  decide +kernel
theorem c4995tr_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995tr.values = true := by
  decide +kernel
theorem c4995t_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4995tl c4995tr (by decide +kernel) c4995tl_closed c4995tr_closed
noncomputable def c4995 : VerifiedNonhalting4 := ⟨c4995M,
  GhostNGram.check_neverHalts c4995M c4995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4995t_closed)⟩
noncomputable def c4996M : Machine 4 := unpackMachine4 18485447337
noncomputable def c4996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330f0cfc300cc3033c0c00c0330003030c
noncomputable def c4996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f33fff03f30fc3f3cfbf3e0fc8c3ef0fbc03
noncomputable def c4996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4996tl c4996tr
noncomputable def c4996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4996t⟩
theorem c4996tl_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996tl.values = true := by
  decide +kernel
theorem c4996tr_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996tr.values = true := by
  decide +kernel
theorem c4996t_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4996tl c4996tr (by decide +kernel) c4996tl_closed c4996tr_closed
noncomputable def c4996 : VerifiedNonhalting4 := ⟨c4996M,
  GhostNGram.check_neverHalts c4996M c4996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4996t_closed)⟩
noncomputable def c4997M : Machine 4 := unpackMachine4 18485447377
noncomputable def c4997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf8c3e0cc83f2f0fbccc03c40cc00c00f033303f1
noncomputable def c4997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcfc3ff0ccc3f00ff03f30fc3f
noncomputable def c4997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4997tl c4997tr
noncomputable def c4997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4997t⟩
theorem c4997tl_closed : every (GhostNGram.checkLocal c4997M c4997S 1) c4997tl.values = true := by
  decide +kernel
theorem c4997tr_closed : every (GhostNGram.checkLocal c4997M c4997S 1) c4997tr.values = true := by
  decide +kernel
theorem c4997t_closed : every (GhostNGram.checkLocal c4997M c4997S 1) c4997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4997tl c4997tr (by decide +kernel) c4997tl_closed c4997tr_closed
noncomputable def c4997 : VerifiedNonhalting4 := ⟨c4997M,
  GhostNGram.check_neverHalts c4997M c4997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4997t_closed)⟩
noncomputable def c4998M : Machine 4 := unpackMachine4 18485447397
noncomputable def c4998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300cf3efcfbc3e00f8c3e0cf803203c43f1333003003c00ccf3303f2
noncomputable def c4998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccffff0fcc33f0ff030c0cf03330fc3f
noncomputable def c4998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4998tl c4998tr
noncomputable def c4998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4998t⟩
theorem c4998tl_closed : every (GhostNGram.checkLocal c4998M c4998S 1) c4998tl.values = true := by
  decide +kernel
theorem c4998tr_closed : every (GhostNGram.checkLocal c4998M c4998S 1) c4998tr.values = true := by
  decide +kernel
theorem c4998t_closed : every (GhostNGram.checkLocal c4998M c4998S 1) c4998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4998tl c4998tr (by decide +kernel) c4998tl_closed c4998tr_closed
noncomputable def c4998 : VerifiedNonhalting4 := ⟨c4998M,
  GhostNGram.check_neverHalts c4998M c4998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4998t_closed)⟩
noncomputable def c4999M : Machine 4 := unpackMachine4 18485447477
noncomputable def c4999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fcc3ef0fbc03f3f00f100c00fc33f03f2
noncomputable def c4999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4999t⟩
theorem c4999t_closed : every (GhostNGram.checkLocal c4999M c4999S 1) c4999t.values = true := by
  decide +kernel
noncomputable def c4999 : VerifiedNonhalting4 := ⟨c4999M,
  GhostNGram.check_neverHalts c4999M c4999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4999t_closed)⟩
noncomputable def c5000M : Machine 4 := unpackMachine4 18485447497
noncomputable def c5000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0fbc0330fc0f10fc8cfc00c00fcf3f0c3e
noncomputable def c5000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5000t⟩
theorem c5000t_closed : every (GhostNGram.checkLocal c5000M c5000S 1) c5000t.values = true := by
  decide +kernel
noncomputable def c5000 : VerifiedNonhalting4 := ⟨c5000M,
  GhostNGram.check_neverHalts c5000M c5000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5000t_closed)⟩
noncomputable def c5001M : Machine 4 := unpackMachine4 18485447537
noncomputable def c5001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f003f3cfc
noncomputable def c5001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030fc8c3ef0fbc3f
noncomputable def c5001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5001tl c5001tr
noncomputable def c5001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5001t⟩
theorem c5001tl_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001tl.values = true := by
  decide +kernel
theorem c5001tr_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001tr.values = true := by
  decide +kernel
theorem c5001t_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5001tl c5001tr (by decide +kernel) c5001tl_closed c5001tr_closed
noncomputable def c5001 : VerifiedNonhalting4 := ⟨c5001M,
  GhostNGram.check_neverHalts c5001M c5001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5001t_closed)⟩
noncomputable def c5002M : Machine 4 := unpackMachine4 18485447577
noncomputable def c5002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10fc8ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c5002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc03f0f83fe3ffbc3f
noncomputable def c5002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c5002tl c5002tr
noncomputable def c5002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5002t⟩
theorem c5002tl_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002tl.values = true := by
  decide +kernel
theorem c5002tr_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002tr.values = true := by
  decide +kernel
theorem c5002t_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c5002tl c5002tr (by decide +kernel) c5002tl_closed c5002tr_closed
noncomputable def c5002 : VerifiedNonhalting4 := ⟨c5002M,
  GhostNGram.check_neverHalts c5002M c5002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5002t_closed)⟩
noncomputable def c5003M : Machine 4 := unpackMachine4 18485447597
noncomputable def c5003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f83f230f833e0fc7cfc03c40fc00c00f033f0332
noncomputable def c5003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcfc3ff0fcc3fc0ccc30f0fc3f
noncomputable def c5003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c5003tl c5003tr
noncomputable def c5003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5003t⟩
theorem c5003tl_closed : every (GhostNGram.checkLocal c5003M c5003S 1) c5003tl.values = true := by
  decide +kernel
theorem c5003tr_closed : every (GhostNGram.checkLocal c5003M c5003S 1) c5003tr.values = true := by
  decide +kernel
theorem c5003t_closed : every (GhostNGram.checkLocal c5003M c5003S 1) c5003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c5003tl c5003tr (by decide +kernel) c5003tl_closed c5003tr_closed
noncomputable def c5003 : VerifiedNonhalting4 := ⟨c5003M,
  GhostNGram.check_neverHalts c5003M c5003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5003t_closed)⟩
noncomputable def c5004M : Machine 4 := unpackMachine4 18626255237
noncomputable def c5004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffffcb3f23fcbc33f3370f1333700c00c3c3003c43f2
noncomputable def c5004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5004t⟩
theorem c5004t_closed : every (GhostNGram.checkLocal c5004M c5004S 1) c5004t.values = true := by
  decide +kernel
noncomputable def c5004 : VerifiedNonhalting4 := ⟨c5004M,
  GhostNGram.check_neverHalts c5004M c5004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5004t_closed)⟩
noncomputable def c5005M : Machine 4 := unpackMachine4 18626255257
noncomputable def c5005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c4ccdf33403100c3c30c0300f1
noncomputable def c5005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffff20fcb3f23fcbc33
noncomputable def c5005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5005tl c5005tr
noncomputable def c5005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5005t⟩
theorem c5005tl_closed : every (GhostNGram.checkLocal c5005M c5005S 1) c5005tl.values = true := by
  decide +kernel
theorem c5005tr_closed : every (GhostNGram.checkLocal c5005M c5005S 1) c5005tr.values = true := by
  decide +kernel
theorem c5005t_closed : every (GhostNGram.checkLocal c5005M c5005S 1) c5005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5005tl c5005tr (by decide +kernel) c5005tl_closed c5005tr_closed
noncomputable def c5005 : VerifiedNonhalting4 := ⟨c5005M,
  GhostNGram.check_neverHalts c5005M c5005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5005t_closed)⟩
noncomputable def c5006M : Machine 4 := unpackMachine4 18626255277
noncomputable def c5006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340f100c3c30c0330f1
noncomputable def c5006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc33cfc8ff2ffcbc33
noncomputable def c5006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5006tl c5006tr
noncomputable def c5006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5006t⟩
theorem c5006tl_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006tl.values = true := by
  decide +kernel
theorem c5006tr_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006tr.values = true := by
  decide +kernel
theorem c5006t_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5006tl c5006tr (by decide +kernel) c5006tl_closed c5006tr_closed
noncomputable def c5006 : VerifiedNonhalting4 := ⟨c5006M,
  GhostNGram.check_neverHalts c5006M c5006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5006t_closed)⟩
noncomputable def c5007M : Machine 4 := unpackMachine4 18626255337
noncomputable def c5007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f23337ccdf0cf00c03c7c3000c0c3000300cd
noncomputable def c5007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5007t⟩
theorem c5007t_closed : every (GhostNGram.checkLocal c5007M c5007S 1) c5007t.values = true := by
  decide +kernel
noncomputable def c5007 : VerifiedNonhalting4 := ⟨c5007M,
  GhostNGram.check_neverHalts c5007M c5007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5007t_closed)⟩
noncomputable def c5008M : Machine 4 := unpackMachine4 18626255377
noncomputable def c5008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c83f2f0ccccdf33700c00c3c3003c4c32
noncomputable def c5008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5008t⟩
theorem c5008t_closed : every (GhostNGram.checkLocal c5008M c5008S 1) c5008t.values = true := by
  decide +kernel
noncomputable def c5008 : VerifiedNonhalting4 := ⟨c5008M,
  GhostNGram.check_neverHalts c5008M c5008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5008t_closed)⟩
noncomputable def c5009M : Machine 4 := unpackMachine4 18626255477
noncomputable def c5009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffff2cfc8ff2f0ccc323337ccd03c4030f0c303cc3c43f2
noncomputable def c5009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5009t⟩
theorem c5009t_closed : every (GhostNGram.checkLocal c5009M c5009S 1) c5009t.values = true := by
  decide +kernel
noncomputable def c5009 : VerifiedNonhalting4 := ⟨c5009M,
  GhostNGram.check_neverHalts c5009M c5009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5009t_closed)⟩
noncomputable def c5010M : Machine 4 := unpackMachine4 18626255537
noncomputable def c5010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc03c70fcc0f00fc0ff03f03fc0cf000c3c30f3c3ff0
noncomputable def c5010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fffcd0fc83cd3337ccd3f37c33
noncomputable def c5010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5010tl c5010tr
noncomputable def c5010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5010t⟩
theorem c5010tl_closed : every (GhostNGram.checkLocal c5010M c5010S 1) c5010tl.values = true := by
  decide +kernel
theorem c5010tr_closed : every (GhostNGram.checkLocal c5010M c5010S 1) c5010tr.values = true := by
  decide +kernel
theorem c5010t_closed : every (GhostNGram.checkLocal c5010M c5010S 1) c5010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5010tl c5010tr (by decide +kernel) c5010tl_closed c5010tr_closed
noncomputable def c5010 : VerifiedNonhalting4 := ⟨c5010M,
  GhostNGram.check_neverHalts c5010M c5010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5010t_closed)⟩
noncomputable def c5011M : Machine 4 := unpackMachine4 18626255577
noncomputable def c5011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff3c83f2f0ccccdf33703c00c3c3003c4cf2
noncomputable def c5011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5011t⟩
theorem c5011t_closed : every (GhostNGram.checkLocal c5011M c5011S 1) c5011t.values = true := by
  decide +kernel
noncomputable def c5011 : VerifiedNonhalting4 := ⟨c5011M,
  GhostNGram.check_neverHalts c5011M c5011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5011t_closed)⟩
noncomputable def c5012M : Machine 4 := unpackMachine4 18626263217
noncomputable def c5012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c034ccdf3340f100c3c3000c70f1
noncomputable def c5012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffff20fcb3f23fcbc33
noncomputable def c5012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5012tl c5012tr
noncomputable def c5012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5012t⟩
theorem c5012tl_closed : every (GhostNGram.checkLocal c5012M c5012S 1) c5012tl.values = true := by
  decide +kernel
theorem c5012tr_closed : every (GhostNGram.checkLocal c5012M c5012S 1) c5012tr.values = true := by
  decide +kernel
theorem c5012t_closed : every (GhostNGram.checkLocal c5012M c5012S 1) c5012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5012tl c5012tr (by decide +kernel) c5012tl_closed c5012tr_closed
noncomputable def c5012 : VerifiedNonhalting4 := ⟨c5012M,
  GhostNGram.check_neverHalts c5012M c5012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5012t_closed)⟩
noncomputable def c5013M : Machine 4 := unpackMachine4 18629471217
noncomputable def c5013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffc038ff2ffcbc330fc8ccdf3340f100c3c30c3c73f2
noncomputable def c5013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5013t⟩
theorem c5013t_closed : every (GhostNGram.checkLocal c5013M c5013S 1) c5013t.values = true := by
  decide +kernel
noncomputable def c5013 : VerifiedNonhalting4 := ⟨c5013M,
  GhostNGram.check_neverHalts c5013M c5013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5013t_closed)⟩
noncomputable def c5014M : Machine 4 := unpackMachine4 18632671217
noncomputable def c5014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23337ccd03c80f100c3c3000c70f1
noncomputable def c5014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ff00ecfc8ff2ffcbc33
noncomputable def c5014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5014tl c5014tr
noncomputable def c5014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5014t⟩
theorem c5014tl_closed : every (GhostNGram.checkLocal c5014M c5014S 1) c5014tl.values = true := by
  decide +kernel
theorem c5014tr_closed : every (GhostNGram.checkLocal c5014M c5014S 1) c5014tr.values = true := by
  decide +kernel
theorem c5014t_closed : every (GhostNGram.checkLocal c5014M c5014S 1) c5014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5014tl c5014tr (by decide +kernel) c5014tl_closed c5014tr_closed
noncomputable def c5014 : VerifiedNonhalting4 := ⟨c5014M,
  GhostNGram.check_neverHalts c5014M c5014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5014t_closed)⟩
noncomputable def c5015M : Machine 4 := unpackMachine4 18635871217
noncomputable def c5015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbccd00cb0f100c3c3003c4ccd
noncomputable def c5015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc333fcbff2c03bc33
noncomputable def c5015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5015tl c5015tr
noncomputable def c5015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5015t⟩
theorem c5015tl_closed : every (GhostNGram.checkLocal c5015M c5015S 1) c5015tl.values = true := by
  decide +kernel
theorem c5015tr_closed : every (GhostNGram.checkLocal c5015M c5015S 1) c5015tr.values = true := by
  decide +kernel
theorem c5015t_closed : every (GhostNGram.checkLocal c5015M c5015S 1) c5015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5015tl c5015tr (by decide +kernel) c5015tl_closed c5015tr_closed
noncomputable def c5015 : VerifiedNonhalting4 := ⟨c5015M,
  GhostNGram.check_neverHalts c5015M c5015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5015t_closed)⟩
noncomputable def c5016M : Machine 4 := unpackMachine4 18639071217
noncomputable def c5016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c5016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ff00e3fcbff20038033
noncomputable def c5016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5016tl c5016tr
noncomputable def c5016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5016t⟩
theorem c5016tl_closed : every (GhostNGram.checkLocal c5016M c5016S 1) c5016tl.values = true := by
  decide +kernel
theorem c5016tr_closed : every (GhostNGram.checkLocal c5016M c5016S 1) c5016tr.values = true := by
  decide +kernel
theorem c5016t_closed : every (GhostNGram.checkLocal c5016M c5016S 1) c5016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5016tl c5016tr (by decide +kernel) c5016tl_closed c5016tr_closed
noncomputable def c5016 : VerifiedNonhalting4 := ⟨c5016M,
  GhostNGram.check_neverHalts c5016M c5016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5016t_closed)⟩
noncomputable def c5017M : Machine 4 := unpackMachine4 18645471217
noncomputable def c5017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ff00e0fc800ef0cc0cd3337c3000c0c3003c7ccd
noncomputable def c5017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5017t⟩
theorem c5017t_closed : every (GhostNGram.checkLocal c5017M c5017S 1) c5017t.values = true := by
  decide +kernel
noncomputable def c5017 : VerifiedNonhalting4 := ⟨c5017M,
  GhostNGram.check_neverHalts c5017M c5017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5017t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
