import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c729M : Machine 4 := unpackMachine4 198385037
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c03ce00f0c03f20c3f400f200338003d003f000c1000f000300c0c0f0300c0f000fd
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 198385057
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303380f2c3cb0cec304c01030400100c003cc00403d
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 198385097
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0cc03033b0ce330f0f2c0c80f2c30403000f00c100f700e
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 1487984817
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03383c300f403003040f2
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 230384857
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3fb0f203f83c300f40c1c30400100c0c0cc0040f2
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 230385037
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefff80fef3f40f20ff803df3f00c1f0f0030f0c0c3c33f0cfd
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 230385057
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0f0fec3c80fe0f0c03d03070c1c00403030f0001f0040f2
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 233584817
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c80fe00f40300304c3d
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 1539184877
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c30f0c00f00f403200c000c03040f2
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 1539185057
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0c0f2c3cb3c3c304c01030400100c003cc00403d
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 1539185077
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c03d00c003c0304c32
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 4102384817
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00383c300f403003040f2
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 14339184837
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f70c1330403d3030ccc00c3030c0300c1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c3c8cf20f0cfc3
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 14339184857
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0f20f0cfc300f40c1c30400100c0c0cc0040f2
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 14339184897
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0030f0cfc3c3c803d03c80c100c0c0cc304003
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 14339185057
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffc303ff3c3c3c83c33f0c03d03070c1c00403030f0001f0040f2
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 14339185077
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f20f0c0ff030403d00c0c3cf0f3c32
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 14339185097
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffc303ff3c3f00c3c33f0c00303cb0f2c30403030f00c100f7003
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 15638384817
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fcf3d03c80ce00f4c3d00c0330030433d
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 15670384817
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f43c100c03f0030403d
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe3ff40f20fc83fe
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 707184837
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303cb0f2cfcc0c1c304ccc00c300cf33003d
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 5827184857
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f4fcc00c0c3033300c1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033cff203c8cf20fc8033
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 8387184857
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff20fcc0f2c3f73fd33c833d00f703d3f300300cc0ccc030733d
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 9667184857
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f0403dc0f430100c0ccc3f300c1
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff20fcccf20ff73fd03c83f2
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 12227184857
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd030403dc0f4ccc00c0cf03fc0fcc
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3330fcc3f2cff40f233c8ff2
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 21187184857
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f0403dc0f4fcc00c03f033300c1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff20fcccf20ff73fd03c83f2
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 22467184857
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0ccc3f303c1
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff20fcccf20ff73fd03c83f2
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23747184857
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0fc80f233c8ff2c3f403dc0f4fcc00c0ccc03073fd
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 710384877
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3c3cb00ecfcf0c100f7ccc00c0ccc03040f2
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 713584877
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcf0f2c03b3f300f40c1c307ccc00c0ccc00040f2
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 726384877
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0cecf3b00e03c83f2cc3833d030403d333003030c0f303f300fd
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 729584877
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c01f00400100c0cccf333001
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf00e00f40f2c3c83f3
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 735984877
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fcf3ce30cc333c03b0ce3ff40f20fc83ce
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 745584877
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03e03cb0f20fcf0c130040c100040303333cccc00403d
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 758384877
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3c0f80f20fcb0fe00f4fcc0304ff000c0cf033303fd
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 1987184897
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3c3c83f33fcf0c100f7ccc00c0ccc03040f2
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 3267184897
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcf00fcfcf0f20fccff300f40c1c307ccc00c0ccc00040f2
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 5827184897
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f2c3f403d03f40f20304fccff30ccc00c0c30f3330c1
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cf003cff3ffcc3f3ffc8033cfcf00f
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 8387184897
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f303c83f2c03c33d030403d333003030c0f303f300fd
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 9667184897
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c01f00400100c0cccf333001
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cff3ffcc3f300f40f2c3cb3f3
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 10947184897
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3303f0ccfc30330ccc0333c0cccc3333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c32cc0c83c3233ff4ccfd30ff43032030f400c1000f733cc0f3333ccccff30c0fd
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f330ccccf33300cc3ff2cffc8cc330cfcb3f32003c80f320cccb33320fccb33f2
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf30f3c0fcf0333c00cf3033ccccf30c3cc00f3303cc3f3333cc03f333fcccf0f
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 14787184897
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f203f70c100f70fdff33ccc3f30c0c00c0c3033300c1
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fff03fc3ff3ff3fcc3f3cfcfff2cfc8ff2c0cfff3
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 16067184897
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcff3ffcc3f303cb0f2cfcf0c130040c100040303333cccc00403d
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 21187184897
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc0f20fcb03f00f4fcc0304ff000c0cf033303fd
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 22467184897
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4fc100f703d0304cc100c0ccc3f303c1
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff0fc8ff2cff40f233c83f3
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 23747184897
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc0fcff20fcf0ff33c803d03c8fcc00c0ccc03043f2
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 25027184897
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f203f70c100f70fdff33ccc3f33c0c00c0c3033300c1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffff3c0fc3ffcfcfcf30fcf0333fcbff233ccff3
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 710385037
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f4cfcf3f00c1f0f00fc00c3c3030f30fc
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcffce0fcf3f30f3b3cef3f40f2c3c8fce
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 716785037
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c8cfdc30403df3f4cfcf3f0c3c00c3c30f0f00c1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303cf0f3cfcf3ce3f3b0ce00380ce0f3bfce
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 726385037
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f30f380f20fc8fce3ff7cfd0ff433d030403d33f7ffd
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 729585037
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf43c100f43013ff3ffc0304cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfceff3bcce0338cce0f380f23ff7ffdf3f7f3d03f4cfd0ff43f2
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 732785037
noncomputable def c780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403d0cf7ffc33f3cfc3ff00c1
noncomputable def c780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c780tll c780tlr
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffce03cc3ce3c3bf0e3f3bc0e0038c0e0cc8ffdfff403203c830e
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tll_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tll.values = true := by
  decide +kernel
theorem c780tlr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tlr.values = true := by
  decide +kernel
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c780tll c780tlr (by decide +kernel) c780tll_closed c780tlr_closed
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 742385037
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ffbcfd03c8ffe00f7cfc0307c3c00c3c3033f0cfd
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 745585037
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fef3f40f23ff80c100f7c3c00c3c3033f0cfd
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 758385037
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0ff40f203f4cfdf3f43f2
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 761585037
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f7ffc03043c133f3cfc00c3c30f0f0ffc
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffefff40f2f3f43fd3ff43f2
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 764785037
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfc00c3c30f0f3cfc
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83f233f7cfd03c83fe
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 710385057
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c010307cfc00c303c33f0001
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccccef0f40f2c3cbcce
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 716785057
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3df0f7c0103070c1f3f000100c0c3c33f3001
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3333bcce03cb0f2c0380f3
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 729585057
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff3d03c8cce00f7c3d00c0cfc030433d
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 732785057
noncomputable def c789tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x27ac08e7743eb7a89dd27ac06e7743eb0239dd24ac08e77400900b54d0fac06e7740000000c00025640f1c0097903c724ac06e774
noncomputable def c789tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x8240006d3493e37984124fa1e6105890001b4d2550004cb493e8598419eb7a89dd000000c4010040002c3493d379841
noncomputable def c789tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 157536626548) c789tlll c789tllr
noncomputable def c789tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x9e07a891e678008e4793d87a891e6481ea24799e001391e4f6008e479ae70008db4f6004e47992001391e648008e479
noncomputable def c789tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x824a1e828609237a0a1ae78de828589287a0a18244de8286b9d37a0a18240008e36b9c00238d6244de828589237a0a1
noncomputable def c789tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 105495143309) c789tlrl c789tlrr
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 66067244121) c789tll c789tlr
noncomputable def c789trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x278006dd923d8023764802404de563d801b764a48006dd92000a1640980013790260005901c08001e4070200000b3448025ea163e
noncomputable def c789trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x9eb7a87a7a7ac08de9e3eb7a87a7a4adea1e9e9e07a87648fac08de9e9e00237648f61ea1d929207a8764a4ac08de9e
noncomputable def c789trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 156766887314) c789trll c789trlr
noncomputable def c789trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x24f6ddad8eb9e87a8ae000407240c000b3490324fa1ea2b989287a8ae6248dea2ba09237a8aeae78dea2ba09287a8ae
noncomputable def c789trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xae7a1dae0eb9e376b83624a1dae0e092876b83ae76ddae0d892376b8324fa1dad8d891b76b838246ddae0e092376b83
noncomputable def c789trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39698525027) c789trrl c789trrr
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39698540718) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187343282337) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x7a8023a1e8de4de01ba1601379059000b000), (unpackWindows 12 2 6 0x9eb92b3ebae78246249e09203d824f009000), c789t⟩
theorem c789tlll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlll.values = true := by
  decide +kernel
theorem c789tllr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tllr.values = true := by
  decide +kernel
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 157536626548) c789tlll c789tllr (by decide +kernel) c789tlll_closed c789tllr_closed
theorem c789tlrl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlrl.values = true := by
  decide +kernel
theorem c789tlrr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlrr.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 105495143309) c789tlrl c789tlrr (by decide +kernel) c789tlrl_closed c789tlrr_closed
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 66067244121) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trll.values = true := by
  decide +kernel
theorem c789trlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trlr.values = true := by
  decide +kernel
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 156766887314) c789trll c789trlr (by decide +kernel) c789trll_closed c789trlr_closed
theorem c789trrl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trrl.values = true := by
  decide +kernel
theorem c789trrr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trrr.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39698525027) c789trrl c789trrr (by decide +kernel) c789trrl_closed c789trrr_closed
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39698540718) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187343282337) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 742385057
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c007c010307cfc00c3c3c33f0001
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccfef0f40f2c3cbcfe
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 745585057
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f803d00c0cfc0307c3d
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 758385057
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43c100f7c3d0ff0ffc00c03f033f00c1
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe0ff8ffefff40f2f3f43fd3ff43f2
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 761585057
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbffd03c8cfef3f403df0f4ffc00c0cfc03043fd
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 764785057
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333f80f20fc83fef3f403df0f4ffc00c0cfc0307ffd
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 713585077
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f0380f2c3c83f3c3070010307cfc00c0cfc000403d
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 729585077
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2f0380ce030403d00c0cfc0c04c3d
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 742385077
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff80f2f0f8ffe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 745585077
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfc3e03cb0f20fcf0c1f0040c1000403033f3cfcc00403d
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 758385077
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303cbc3e030403033f003d
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 761585077
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403d03f40c100c0cfc3ff03c1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fefffbc3e3ff40f20fcbcfe
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 764785077
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff8cfef3f8ffe0fc803d03c8ffc00c0cfc0307c3e
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 1987185097
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d03cbcc1c304cc100f4cfcf3f00fc00c3030c3f00c1
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3cff3ffcc3f333cbcf2cfccc0f
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 3267185097
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3fcfff30fcc0f2c3cb3f3c3070010307cfc00c0cfc000403d
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 5827185097
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc80f203f70fdc3cb0c1fff00c1f3f003030c0cfc3ff003d
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccf033f0cf0f3f00fffcc00fcfcc033c0cc3f33fcfc0f
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 12227185097
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803d0cf40fd33f0ffc00c0c303cc00c1
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 16067185097
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcff3ffcc3f303cb0f2cfcf0c1f0040c1000403033f3cfcc00403d
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 21187185097
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f03c83f3030403033f003d
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 25027185097
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc03d03c8ffc00c0cfc03043f3
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 774385037
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfd03c83ce03f00c100c3c3030f003d
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 774385057
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0103070c1c3f000100c003c03f3001
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf3ce3f383f3033b0cef3f40f2c3c83ce
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 8479984817
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3304fc100c0330030403d
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f383330fcccf2cff4ffd03c8ff2
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 21279984817
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f403dc0f40fd33043c100c03f00304fc1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce0ccc3f333c83f2cff4ffd03c8ff2
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 806384837
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f7ccc00c300c33300c1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccffec3c83fecffbffe
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 806385037
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ffbcfd03c8ffe00f7cfc0307c3c00c3c3033f0cfd
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 806385057
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd03070c100f4001c004cfc00c3c3cf3f3c01
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fff83f3cfcc3fecff8cfe03cb0f2f3f8ffe
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 806385077
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff80f2f0f8ffe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 838384837
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3333bccecfcc03d03c80c100c300cc3070f2
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 838384857
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccccef33b3f303cb0c100f400100c300c03070f2
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 838384937
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f380f20cf40fd0fc80c1c3333ccc03003030c0f30cc3003d
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 838384957
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c01030700100c300c0004c01
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce03cb0f233383f3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 838385057
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfccec3c8cce0fcc03d03070c1c004030c0f000130040f2
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 838385137
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc83fd03c8cce03070fccff0ff000c0cf0c0f003d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 8521584817
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfce0fccff203c8cf2333b0fd0cf733d00f40300cc00c1c0f73fd
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 21321584817
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f43c100c03f0030403d
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfce0fccff203c8cf20fc8cce
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 2127984817
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3f3383f33fcc0f2c3cb0c100c00c100f4cce
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 8527984817
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f33338fcec03c0f20cf40fd030403030c0f3000f43f2
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 21327984817
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcccce3f3b03f03c803d0ff4ff000c0cf003043f2
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 870384857
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3fb0f233f83f300f40c1c30400100c3c0cc0040f2
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 870384937
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300f40f233fbc0c00c000c30300c1
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 870384957
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f203f8cfe030403d00c0c0cf030c3d
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 870384977
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300c13333ccc3f30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f33cf8cfe0ff83f230f8ffd33f43fd03c833e
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 870385037
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe33fbcfd03c83fe00f7cfc0307c3c00c3c3033f0cfd
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 870385057
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfec3c8cfe0fcc03d03070c1c004030f0f0001f0040f2
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 870385137
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff80f200f40fd0ff43f2
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 870385157
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7ffc0307cfc00c3c3c33f0ffc
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f20ff4ffd03c8cfe
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 870385177
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303c8cfe0304030f0f003d
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 873584817
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303c8cfe00f40300307c3d
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 886385037
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcccfe0ff8ffe0ff40f203f4cfdf3f43f2
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 2179184937
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c0f20cf40fd0fc80c1c3333ccc03003030c0f30cc3003d
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 2179185057
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3c3c83f33fcc03d03070c1c004030c0f000130040f2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 2179185077
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c803d30c80c100c003cc0f30c1
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fff30fcf3f33fcc0cf
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 2179185137
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83fd03c83f303070fccff0ff000c0cf0c0f003d
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 4742384817
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcc0f2c3cb0c100c00c100f700e
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 4758384817
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0cec03b30ecf380f20cf40fd030403030c0f3000f43f2
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 4790384817
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb03ec3f83f303c803d0ff4ff000c0cf003043f2
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 8579184997
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc03d0cf40f2f03030c00c000c30300c1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0ff03ff0ff3cc3f3f0ccf33fccc00f
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 8579185057
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f0403dc0f40c100c03300cf0cc1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccccf0f3ccf2c3f73fd03c8ff2
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 14979184837
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d03cbcc1c304cc100f4cccf33300c00c3030f0300c1
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f333cbcf2cfcccff
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 14979184857
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcf0f20fccff300f40c1c30400100c3c0cc0040f2
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 14979184897
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3f0cc3f33fcf03303cb0f2c304030f0300c100f4c33
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 14979184937
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00f40f20fcfc0c00c000c30300c1
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 14979185057
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3c3c83f33fcc03d03070c1c004030f0f0001f0040f2
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 14979185077
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03c83f333fc03d00c3c3c0307c32
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 14979185097
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc03d00c3c3c03040f2
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 14979185137
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc0f200f40fd0ff43f2
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14979185197
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03c83f30304030f0f003d
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 21379184997
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff40f200f433d03f4fcc0304ccc00c00f00f303c1
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfc3f0ccccf30fcc33f
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108
