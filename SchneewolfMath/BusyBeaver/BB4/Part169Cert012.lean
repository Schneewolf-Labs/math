import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c536M : Machine 4 := unpackMachine4 25354877217
noncomputable def c536tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x82b57049b9aa856b90049b9aa8000b7049b9aa882b50049b9aa8000000000018000000935e918000000ab5e9180bab50049b9aa8
noncomputable def c536tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x56b97cd5b9aa882b57cd5b9aa8bab57cd5b9aa856b90cd5b9aa856b97049b9aa882b50cd5b9aa8bab50cd5b9aa8000b7cd5b9aa8
noncomputable def c536tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3284614971628200) c536tllll c536tlllr
noncomputable def c536tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xd5d5a93735bc1e415a93735bc12dd5a93735bc12ab5c00012bc1d5d5a00012bc1e5d5a00012bc1d415a93735bc1e415a00012bc100005ab735ba9d415a00012bc10000500006ba9000aacd5b9ae80000000003281000006bd232810000593735ba92dd5a00012bc1
noncomputable def c536tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730221746920) c536tlll c536tllr
noncomputable def c536tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xd415a937356dd2ab5c000126dd00005937356ddd5d5a000126dde415a000126dd2dd5a000126dde5d5a000126dd00005000126dde5d5aab735bc12ab5cab735bc12dd5aab735bc12ab5c93735bc1d415aab735bc1e415aab735bc1d5d5aab735bc1d415a000126dd
noncomputable def c536tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xb70000091a00005935e950e00005ab5e950e000aa00000302e5d5aab7356dd2ab5cab7356dd000050000050e2dd5aab7356ddd415aab7356dde415aab7356dd2ab5c937356dd2dd5a937356ddd5d5a937356dde5d5a937356dd00005ab7356ddd5d5aab7356dd
noncomputable def c536tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4012506950620893) c536tlrl c536tlrr
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4043293276199873) c536tll c536tlr
noncomputable def c536trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x2dd5aab735836d415aab735836e415aab735836e5d5a937358362dd5a93735836d5d5a937358362ab5c93735836d415a93735836e5d5a000128362ab5c000128362dd5a00012836000aacd5afd26d415a00012836e415a00012836d5d5a00012836e415a93735836
noncomputable def c536trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xbab57049b9556000b7049b955682b57049b9556bab50049b955656b970000094a82b50049b955656b90049b955682b570000094abab500000094a56b900000094a0155a6e6ade3ee5d5aab7358362ab5cab7358360155a0024de3e82b500000094abab570000094a
noncomputable def c536trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3761818702141494) c536trll c536trlr
noncomputable def c536trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x56aea6e6add66d720a6e6add66016ea6e6add66d72ea0024dd66016ea0024dd6656aea0024dd6656a0a6e6add6656a0a0024dd66bab57cd5b955656b97cd5b9556000b7cd5b955682b50cd5b9556bab50cd5b955656b90cd5b955682b57cd5b9556d720a0024dd66
noncomputable def c536trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x155a6e6adcf3d72ea6e6adceb0155a0024dcf3016ea6e6adceb56a0a6e6adcebd720a6e6adceb56aea6e6adceb56aea0024dcebd720a0024dceb016ea0024dceb000006e6ad79700000049af48300000cd5af483000000024d79756a0a0024dcebd72ea0024dceb
noncomputable def c536trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3785525897649510) c536trrl c536trrr
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1525671245092182) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730221706534) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xcd5b9049b9ab7359373500012cd5af049af6e6ad0024dab5e9935e900000), (unpackWindows 22 4 5 0x2ab5ce5d5ad5d5a2dd5ae415ad415a0155a56b97bab5782b57000b756b90bab5082b50d72ea56aea016ead720a56a0a000aa0000500000), c536t⟩
theorem c536tllll_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tllll.values = true := by
  decide +kernel
theorem c536tlllr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlllr.values = true := by
  decide +kernel
theorem c536tlll_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3284614971628200) c536tllll c536tlllr (by decide +kernel) c536tllll_closed c536tlllr_closed
theorem c536tllr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tllr.values = true := by
  decide +kernel
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730221746920) c536tlll c536tllr (by decide +kernel) c536tlll_closed c536tllr_closed
theorem c536tlrl_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlrl.values = true := by
  decide +kernel
theorem c536tlrr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlrr.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4012506950620893) c536tlrl c536tlrr (by decide +kernel) c536tlrl_closed c536tlrr_closed
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4043293276199873) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trll_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trll.values = true := by
  decide +kernel
theorem c536trlr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trlr.values = true := by
  decide +kernel
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3761818702141494) c536trll c536trlr (by decide +kernel) c536trll_closed c536trlr_closed
theorem c536trrl_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trrl.values = true := by
  decide +kernel
theorem c536trrr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trrr.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3785525897649510) c536trrl c536trrr (by decide +kernel) c536trrl_closed c536trrr_closed
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1525671245092182) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 3) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730221706534) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 7819061217
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dc3c4cf1f3c4031c0c4c3000c3030f0c00f1
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc0e300fc03c008c02c334ccdf334c0e
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 7819069217
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3337cf1c3c4cf10334031c0c4c3000c3030f0c00f1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03cc03000f003f00f00e3038c02000b002003bc0e
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 7819077217
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1f0c303100c303030c00f1
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03f00c00f3008c0e3337ccdc00bc0e
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 7819093217
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303340ccd333c4c0f1033c400cd300c43330cccc33030000c0303000cc000f1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333033003f3003ccc3830030cc0c300ecc038c0c23000b300233308330e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 7819101217
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330023300800cd30cc400f130008c031330c40c30000c030300f0c00331
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0f00cc00f3303c300e0f03830c230c0b3302cc3083003
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 7819109217
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3300b3c023000800f100337300200cc4c031330c40c30000c030300f0c0c331
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30c3cc00f0300c3c033303c300e0f03830c230c0b3302cc3083003
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 7819117217
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033003f30020c0383003003c400cd000c03030300c4c002
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 7819149217
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f133c7cf1f0c303100c303030c00f1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03f00c00f3008c0e33f7cfdc00bc0e
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 7819173217
noncomputable def c545tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa87336baa0721ccdaea82e8baeabaa02a2ebaaea81c8baeabaa0000acdaea80a872eabaa0721cbaaea80000336b180000000006000002eab180000abaaea82e872eabaa0
noncomputable def c545tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55632810001b58ca06e8b824cde02a2e0933781c8b824cde00000000ca04a87024cde0721c0933782e8bb36baa02a2ecdaea81c8bb36baa0000a0333782e87024cde0
noncomputable def c545tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3197388634784) c545tlll c545tllr
noncomputable def c545tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1174499bbb9015155d5774054499bbb94391b5d6ee51746d75bb94391266eee50e45575bb945d155d6ee405c00008990001b5d5654000199b595015155d6ee40546d75bb9
noncomputable def c545tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1500000c08b88800030243b0001a3c50ec00128f145f0004a3c4054499b5dd4391266d7750e46d755dd45d155d57740546d755dd45d1b5d5775174499b5dd
noncomputable def c545tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160804521437) c545tlrl c545tlrr
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89609621) c545tll c545tlr
noncomputable def c545trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1174199b72e0151266dcb8054199b72e4391b5d5cb91746d7572e4390666dcb90e4557572e45d155d5cb9d88800091a000abaad038002b36b40e015155d5cb80546d7572e
noncomputable def c545trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e8baeab4562a1ccdad158a8baeab456721cbaad15ae872eab456722ebaad159d88800094abe2200025290e40012e3245d1266dcb90e40006e3245d0004b8c8a872eab456
noncomputable def c545trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160792094510) c545trll c545trlr
noncomputable def c545trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c8b824c46eba2e09311bae87024c46e2a1c09311b9c87024c46e2a2e09311b8a8700cc46e721c03311b9c8bb36b456ba1ccdad158a8bb36b456ba2ecdad15ae8700cc46e
noncomputable def c545trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43b0004991d17c0012647722e097308ee8b825cc230170001991dc87025cc23ba1c097308ee8700dcc232a1c037308dc8700dcc232a1c097308ca8b825cc23
noncomputable def c545trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671116323) c545trrl c545trrr
noncomputable def c545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1960438051926) c545trl c545trr
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1266cccded75aaea004812600cc66d6baac0030000), (unpackWindows 14 3 5 0x117c21d80171745dc8b9517ba1ce438a8722e8439002a00028000), c545t⟩
theorem c545tlll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlll.values = true := by
  decide +kernel
theorem c545tllr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tllr.values = true := by
  decide +kernel
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3197388634784) c545tlll c545tllr (by decide +kernel) c545tlll_closed c545tllr_closed
theorem c545tlrl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlrl.values = true := by
  decide +kernel
theorem c545tlrr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlrr.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160804521437) c545tlrl c545tlrr (by decide +kernel) c545tlrl_closed c545tlrr_closed
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89609621) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545trll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trll.values = true := by
  decide +kernel
theorem c545trlr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trlr.values = true := by
  decide +kernel
theorem c545trl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160792094510) c545trll c545trlr (by decide +kernel) c545trll_closed c545trlr_closed
theorem c545trrl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trrl.values = true := by
  decide +kernel
theorem c545trrr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trrr.values = true := by
  decide +kernel
theorem c545trr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671116323) c545trrl c545trrr (by decide +kernel) c545trrl_closed c545trrr_closed
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1960438051926) c545trl c545trr (by decide +kernel) c545trl_closed c545trr_closed
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 7819181217
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0c003100c303030c3031
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdcfc4ff1ffc4cfd
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc0e033b0ce003b00e000b0023008c0e
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03f00c00fff380030f3b3ce3f3b003
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 7819189217
noncomputable def c547tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8156405907dc0839901641f7080e6405907dc0855901641f7080e4805907dc0855201641f700000000000c00000500641f7020e4805907dc2055201641f70
noncomputable def c547tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x855641f359408155907d94900839641f3594080e5907cd6500839641f6524080e5907d94900000641f3454015c000015190002107cd546402155907d949
noncomputable def c547tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c547tlll c547tllr
noncomputable def c547tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x107cd1809565c0005958900528000018085715000006023927000165625549c000595890008107cd55a4e49c000195895527000065624e65c00059589
noncomputable def c547tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2107cd68e8080e5907d23600855641f48d808155907d23600854641f48d808151907d23649c5400005868020e1907d23602038641f48d8020e5907d236
noncomputable def c547tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839054) c547tlrl c547tlrr
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8887781018981) c547tll c547tlr
noncomputable def c547trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x65c5400005968000841f34e560008107cd395927150000165a5522800168908e64a0005a2423922800068909548a0001a2423922800168909564a0005a242
noncomputable def c547trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x21564059029fa055201640a7e20e64059029fa039901640a7e20e48059029fa039201640a7e80e48019029f8855200640a7e81548019029f8855201640a7e
noncomputable def c547trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144663095020158) c547trll c547trlr
noncomputable def c547trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2154805a270ae055200689c2b20e4805a270ae039201689c2b20e4801a270ae039200689c2b00001f346200c00007cd6a02300014000670ac855200689c2b
noncomputable def c547trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1f35a820d549c00059057399700016415d565c000590578156405a270ac015c0001905720e6405a270ae039901689c2b2156405a270ace49c00059057
noncomputable def c547trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568799722511403) c547trrl c547trrr
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568829786983038) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 138545420858) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x5907c641f0005805900064107cd000180000), (unpackWindows 21 3 6 0x2055970e65c55270e49c00572055921566039920e6408150085605522154a039220e48080e008380008000140000), c547t⟩
theorem c547tlll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlll.values = true := by
  decide +kernel
theorem c547tllr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tllr.values = true := by
  decide +kernel
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c547tlll c547tllr (by decide +kernel) c547tlll_closed c547tllr_closed
theorem c547tlrl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlrl.values = true := by
  decide +kernel
theorem c547tlrr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlrr.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839054) c547tlrl c547tlrr (by decide +kernel) c547tlrl_closed c547tlrr_closed
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8887781018981) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trll.values = true := by
  decide +kernel
theorem c547trlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trlr.values = true := by
  decide +kernel
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144663095020158) c547trll c547trlr (by decide +kernel) c547trll_closed c547trlr_closed
theorem c547trrl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trrl.values = true := by
  decide +kernel
theorem c547trrr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trrr.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568799722511403) c547trrl c547trrr (by decide +kernel) c547trrl_closed c547trrr_closed
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568829786983038) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 138545420858) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 7819197217
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33003f30020c0383003003c400fd000c03030300c4c002
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 9099093217
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c300f3c008300e0c00c000d300083031000c0c031003c73002
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 9099173217
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280cccd90001ad3165405b0000899000b2d32a84000316328100000000600000698b1800000000ca040001b4c595
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x546b4c72e000a0001038002e98b40e01506d31cb805400003020151a933364a8b00da8e92a2d2d6a3a4b688000302
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22576155865) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1168ea5a96a2a1d2d6b4c9168800696a45a2696a5a805a9a5ad322a32034b4c8a8ccb52d322a1c036b4c805aea5ad32
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x546a5a667000b2d6995c00280da6670150696999ca8b00d264701506d6acec0546b5ab3b016c001991ca8b4b52647
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671116067) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24830307634) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x12d6b52d1a5a01b52d480696b4c3699a62c0030000), (unpackWindows 5 3 5 0x1516016c02a00028000), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22576155865) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671116067) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24830307634) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 14219093217
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd33334ccf1303c40cf1303373330300c40330000c330300ccc000f1
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0cc03f0c00f30030cc0f300e0cc38ccc2cc008c0c20c03b330e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 14219173217
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812a1c08ef361c87023bcd8aa1c08ef361d668000898000000006000006f2b1802d9a0002260002823bcd8
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54000030201511de6ae50e44779ab945511de6ae405b0011db500011de565405b000099943ac00026650eb0011db5
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106312321) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8a823b466721c000111aa8700004462a1c08ed198002ef2b40e2da60000c09d698000302000a0001038054477972e
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10eb00066cf721c001ac8ea870006b23016c0019b3c0028006b23aa2a08ed1990e4001176e45500045db8a870006b23
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961325999206) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160714912514) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x23b8ef200477958000), (unpackWindows 13 3 5 0x21d6016d5455c8a9515aa1ce438a8722a8439002a00028000), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106312321) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961325999206) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160714912514) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 14219197217
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcfc300fc3c33038c03cf0f00203f70fd03c403030c3031c3c4c02
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 20619061217
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33400d0334ff10fc73f1ffc40f100c703133c003003c30f0f3c30f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc0300ff003f338003300cc0e300b00e000b3cd3f37fcdc008cce
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 20619069217
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ff10fc73f1ffc40f100c703133c003003c30f0f3c30f1
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc0300ff003f338003300f0ce30380ce0038002c008c02c038cce
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 20619077217
noncomputable def c556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb3cd3f37fcd3fc7ff1c3c43f1cfc43cd
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c556tll c556tlr
noncomputable def c556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce3f38ccef3383ce30380ce300800ec03b0ce
noncomputable def c556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3fff00c03f000f003300f03f
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tll.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tlr.values = true := by
  decide +kernel
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556trl.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556trr.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 20619093217
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16c000226400000032810001950ca0400019b9515b450033736235400cdcd800000000600000372a180000a0337362b5400cdcd8
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11688000302aa2c000232405400003022da20000c0805b19b98b9b46a66e6a8635a99b9aa1ad6a66e6a8628b00008c9
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783992724129) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d1a80cd4668d50001b4dab540006d362da2033519805419b972a000adca903a28d000091aaa34000246ad140006d36
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b540012b6baa2c0019b1ed140012b6b8d50004adac05b00066c7ad6a03351980028006b23000adcbac8e28b00066c7
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429475935334) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19b9019adca80030000), (unpackWindows 12 3 5 0xaa2d145805b56b58d6b68d4b68d6a88d5168a00028000), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783992724129) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429475935334) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 20619101217
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19b9515016c000226400039a3281ad50033736000000032810000dca8a06d1400cdcd82d50033736000280cdcd80000000060000065cd1800150033736235400cdcd8
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11688000302000a00010380540000302aa2c0002324a8b19b98c92da20000c0a35a99b9aa1ad6a66e6a86d1a99b9aa145a266e6a8405a99b9aa12d6a66e6a8628b00008c9
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698063521) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d1a80cd4662d6a033519916880cd4660150dcbb4d8a8d19b993a016a0335198b540006d368d50001b4d800299b972a8a34000246aa8d000091ab450001b4dab540006d36
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad50004adac0543732b6bb450004adacb540012b6b8d50004adaca8b00066c78a2c0019b1c0028006b23ad6a0335198000372e697016c0019b1ea8b00066c7
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429475935334) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 777835534) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcdcb72ecb9a03340030000), (unpackWindows 17 3 5 0x55168a2c545805b56b58d6a5ad6d1a80b545a35aa235416a8b45002a00028000), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698063521) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429475935334) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 777835534) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 20619109217
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10fdb266400299fbba9000067ed8540000003281000107eca0405c00009999dd4033f78313500cfde02dd4033f78000280cfde0000000006000006e0fda00154033f782f7500cfde0
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f6c302000a0001438b8980003022ab067ee744055000030256260000c0af7b99fbba99ab00002744b7b99fbba9016e67eeea713b99fbba99dee67eeea6eac00009d1
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480046132137) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb7b80cf56e9dee033d5b805b80cf56e2ab867ee90958980cf56ec4ee033d5ba7750006e3ebdd4001b8fb1350006e3ebab8000286808999fb8322dd4001b8f80553f70e3e
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f750014c730154fdd31ccb750014c730010fdc1f3f1350014c739dd400531ccaac00067cf9ab00019f3c0028006c2b000bb83d5b80006d8640301700019f3eeac00067cf
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968034670) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658047887898) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x67edfb86e0f019efdb00030000), (unpackWindows 18 3 5 0x2eac4d582ab002e2f7bcef72def89dc05bab13bdd53ba8b75626a015400200028000), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480046132137) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968034670) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658047887898) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
