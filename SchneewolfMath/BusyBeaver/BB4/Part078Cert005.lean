import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part078
noncomputable def c894M : Machine 4 := unpackMachine4 1071039347
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff303cfcf3f0ccc3e3cfbf330cf40310cc4ccc00003c03f300f2
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 12590887367
noncomputable def c895tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fccff33ccc00000c033303cc
noncomputable def c895tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf8ff20cc80f233c8c3e
noncomputable def c895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c895tll c895tlr
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f003cc0f3c3cff333cfcf3f0cfcfefff8033fccfff3
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c895t⟩
theorem c895tll_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tll.values = true := by
  decide +kernel
theorem c895tlr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tlr.values = true := by
  decide +kernel
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c895tll c895tlr (by decide +kernel) c895tll_closed c895tlr_closed
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 16430887367
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c0cc30f33c3f8303e00cfbf0fe003cbf03103cc803cc0000030cc000c433f2
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 25390887367
noncomputable def c897tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fccff33ccc00003c033303cc
noncomputable def c897tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf8ff20cc80f233c8c3e
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c897tll c897tlr
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fcff3f3cc3f3fccfcfefffbc3333cfff3
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c897t⟩
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tll.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tlr.values = true := by
  decide +kernel
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 2350887387
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccc3e3cfbf330cc4fcc00c43c000000c033300f2
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 3630887387
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fcb0f103c8cf200c70310000cccf3300f1
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33fbcfeffc8c3ef0fbc33
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 4910887387
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30fbc3300c400033300f2
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 6190887387
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3f3ffcc0f3f0cff33f3ccc3e0cc40f23f300000f00ccc00c4f3e
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 8750887387
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc0f230f8fcc0000ccc00c4f3e
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 10030887387
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc0f230f8fcc0000ccc00c4f3e
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 11310887387
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313f33fcc00c4ccc00000c00333ccc
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbcf2ffcbf3230cbc323cc80f2
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c904tll c904tlr
noncomputable def c904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cfc330ccfcfef0f8f3efcfbffe
noncomputable def c904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30ff3cfff3f03cf0f
noncomputable def c904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c904trl c904trr
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904trl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trl.values = true := by
  decide +kernel
theorem c904trr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trr.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c904trl c904trr (by decide +kernel) c904trl_closed c904trr_closed
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 12590887387
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccf3e00cff3303c80310cc4ccc00000c03f30c3e
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 17710887387
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3330fbc3e0cfc0f233cbccc0000ccc00c7cf2
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 18990887387
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e00c433103c83cc00000c03330fcc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff3ffcccf3f0cc333fccfcf3
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 21550887387
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccf3ef0cfcf303c80310cc4ccc00000c03f30c3e
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 24110887387
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc33ff0cff33f3cc0f230f8fcc0000ccc00c4f3e
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 25390887387
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff3cfff3fcccf3ef0cc0f303c80310cc4ccc00003c03f30c3e
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 1070919427
noncomputable def c911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003c03f00cc00003c00fc03cc0
noncomputable def c911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340310cc4ffcfcf0cfcf3f3ffc
noncomputable def c911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c911tll c911tlr
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f3cfcf0f3fccc0f3f3cfc333cfb03303c830d3c37f0d30fb333
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c911t⟩
theorem c911tll_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tll.values = true := by
  decide +kernel
theorem c911tlr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tlr.values = true := by
  decide +kernel
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c911tll c911tlr (by decide +kernel) c911tll_closed c911tlr_closed
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 1070935427
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303c8c3e30340310037c0d33f0c3cf0f3c000000c0000f3cfc
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 1070943427
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc333037c0d03cbcfc00c7c3c0003c0033f000d
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 1071015427
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cfc3d00c4c3d03c80fc33f0c3c0003c00f0f3cfc
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 1070943447
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0340f230f800d0000cfc00c4c0d
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 12590887487
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0cc40f230f8ffc00000c033f0031
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3c00ff0cff33f3ccc0f
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 25390887487
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0f230f8f3e3ff003100003c033f0331
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 1070887527
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330cc4ffc00c4cfc00003c00ff00f2
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 1070903547
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f340f230f800d0000cfc00c40cd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 1070935547
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc0310f34cfc00003003ff00f2
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 1070943547
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc3310f34ffc0000cfc00c40f2
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 1070959547
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0ccc3e3cf83330f340310cc4cfc00000c03ff00f2
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 1070975547
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c8c3e00c400033f03fd
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 1071015547
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330ff40310cc4cfc00003c03ff00f2
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 1071039547
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3cc3f3f0ccc3e3cfbf330ff40310cc4cfc00003c03ff00f2
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 12590887567
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0cc40f230f8ffc00000c033f0031
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fcf300cfc33fccfff3
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 25390887567
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0cc40f230f8ffc00003c033f0031
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f3f0cff33f3cfff3
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 2350887587
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffc00c4cfc00003c003f03fc
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3ffcff3330f8f3ef0cfcf3
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 4910887587
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8c32f0c80f200c70310000cfcf3f3032
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc3fbc3330fbc3e03f8c0f
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 6190887587
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e00cc33103c8c3e33f0ffc00000c00f00031
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cff3cc3f30ccff3303cfff3
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 8750887587
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff333cfbc33f3cc03103c8cfc00003003ff0c3e
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 10030887587
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff333cfbc33f3cc33103c8ffc0000cfc00c4c3e
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 11310887587
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf8c3ef0f8cf20cc80f23fc80313ff3ffcf3f00000f00cfc0ff0331
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3ff0fffcfc0ff33c3f333cfcf3f0cff3ef3fbffefcccff3
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 12590887587
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff3cfff30cccf3ef0cff3303c80310cc4cfc00000c03ff0c3e
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 15150887587
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff30fbc3300c400033f00f2
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 17710887587
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbc3203cbcfc0000cfc00c4cfe
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 18990887587
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc0f230fbcfc0000cfc00c7c33
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 21550887587
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3fffcccf3ef0cfcf303c80310cc4cfc00003c03ff0c3e
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 24110887587
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f3ffbc33f3fc3f230f80310000cfc03c8cfe
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 25390887587
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcfff3fcccf3ef0cfcf303c80310cc4cfc00003c03ff0c3e
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 1134895227
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfcf2c3c8cf230f8ccdf334031000300cc0c40f2
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 1134895327
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333340f230f80310000c00c03000d
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 1134895427
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0f8cf203cb0f2f3c8ccd003700d00c4000300303cc0c7ccd
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 1134895527
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc733cc3f33fc0f00fc000000c0330303c
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf303c8c3e0c34ccd3f34f3e
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 1134935227
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc3333340310cc43c000000c00c30fcd
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 1134935267
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c8c3e00c40000c30ccd
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1134935327
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcd03c8031000030c3334c3e
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 1134935347
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcd03c8031000030c3334c3e
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 1134935367
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a74fd6501db5aead300000002281000e002f514076813ab4c00000000400000017ab1c0001a7eac70076a6bab4c
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed98000eae0000bd58e080003f56382000e000a258ed9d6b5d753b6600275d4ed98135d753b669ad75d40000045382
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1031077221) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76d74f9ea000fa7e9b68076800b9ea01da9d3e7a8ed9d6baebe000f5d5b2d8ed9813aebe3b669aebaf8003817a6da
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6cfb5ad6badb3e8135aeb6cfa9ad6bac07cd6ba7db01e2000162c07c813a7db01f29ae9f6db3e8009aeb
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1872203089027) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980774070) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5d26bad3f405e809d56b54d6a04d6ba7a74f001600240010000), (unpackWindows 4 3 5 0x3b6603b40038000), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1031077221) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1872203089027) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980774070) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 1134935427
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc3333340310c34fc00000cc00cf0fcd
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 1134935467
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfcf203c8cf230f80313334f3c000033cfcf3ccd
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 1134935487
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff333cfbc3333cc0f20f34fcd00c40000c0033c3334c3e
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 1134935527
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf333f34331333433c00000c000c40f2
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 1134935567
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcd03c8031000033c3334c3e
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 1134943207
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccfcd03c830d00000313334c3e
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 2414951207
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20c33403cd03cc8f03100003c000000c7f031
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3c0cc30f33c03cf0fe0c0f8033e0c3fbf0fe
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 2414959207
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccc3e3cfbf333f3433133343c000000c000c40f2
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 8814959207
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc0f230f8ccd00000313f34f3e
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 15214959207
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc303fc003cc03f300fc0003c000000030003c000fc00
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc34f00d0f034fc0d003c4000d0f303fcc0000c4300d
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc30fe0f3f8003300fc8303e0c3343ccd003c83c3e
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33f0f0fcfc3f00cfc303f3f0ccf333000fcf03f
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 21614959207
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccf3ef0cfcf303c8ccd3f3403100000c00cc4c3e
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 1134975327
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333f40f230fbc0c000000c3030031
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 1134975527
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e33f4ffd03c8f3e
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 1135015227
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333f40f230f83cc000000c0330031
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1135015247
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e03c8c3ef0cc3fd03f4cfd00c40000f003cc0cc4ffd
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 1135015327
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccccfd3ff43cc000030000c40f2
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 1135015347
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccccfd3ff403100003cc0cc40f2
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 1135015427
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f230f8cfd00c4c3df0f7cfd
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1135015447
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c8c3e00c40000ff0cfd
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1135015527
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf333ff433133f43fc00003c000c40f2
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 8815039207
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff333cfbc33f3ccffd03c8031000030033f4c3e
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 21615039207
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3fffcccf3ef0cfcf303c8cfd3ff403100003c00cc4c3e
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 8878887327
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f8cfef0cc031000000c30300f2
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 8878887387
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbc33003c0f20000c0c00c4c3e
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 8878887527
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf833103c8c3e3cf00fc00003c030f0031
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf33ffbc33fccfff3
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 8878887587
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf80f230f8f3c000030030f0031
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f033fcf33ffbc33fccfc0f
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 21678887327
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c8c3e3cf8fcc000030c3330031
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 21678887387
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f230f8f3e3f3003100000c03330331
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 21678887527
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf833103c8c3e0ff0ffc00003c033f0031
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33ffbc33fccfff3
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 21678887587
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f230f8f3e3ff003100003c033f0331
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcffcff0fffff3f0cff33f3cfc3f
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 3822935207
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c8c3ef0cc00d0000c0000c700d
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 3823015207
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3f0003100000c03300331
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc3303c8c3e3cfbf33
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 8942887227
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccf3ef0cfcf303c80310cc43c000000c00c30c3e
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 8942887247
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf2c0c40f1c3c4f0cfc33c0c0000c0c0c30031
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3e0fc8ff2ffc8cfe
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 8942887267
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30fbc3300c40000c300f2
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 8942887287
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cc0f30fcc0f2000030c00c4c3e
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 8942887327
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf8031000030c03cbc33
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 8942887347
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf8031000030c03cbc33
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 8942887367
noncomputable def c988tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c33f0c00c7c0c0000300303030c
noncomputable def c988tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200f80f2f0c8f32fccbcf2
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c988tll c988tlr
noncomputable def c988trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccfffe3cfbf3ef3f8c33
noncomputable def c988trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cfffcfc0ffc3cccf
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c988t⟩
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tll.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tlr.values = true := by
  decide +kernel
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988trl.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988trr.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 8942887387
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccff3cff3303cc3f300ccc3e3cf8031000030c03cbc33
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 8942887447
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30f83fef0cccf1000033c00c40f2
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 8942887467
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3ef3c8c3ef0cc03103c8f3c000033cfcf0cf2
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 8942887487
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cff333cfcf3ffcfc3330f8f3e00c40000c0033c03cbf33
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 8942887527
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f833103c833c00000c000c4f3e
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 8942887567
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf8031000033c03cbc33
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 8942887587
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0ccc3e3cf8031000033c03cbf33
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 10222935207
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf830d000003103cbc33
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 10223015207
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f833d03c803100000c00cc4f3e
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 15342887327
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8c3ef0cfc0c000000c3030031
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 15342887527
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333ffc3303c8c3e3cfbf33
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 21742887227
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8c3ef0cc3cc000000c0330031
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 21742887267
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0ff833e00f8c3e3cf80310cc40cc00003c00f300f2
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff30fcf3f33ffcf33fcff33f0ccf3333cfff3
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 21742887287
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffff3fccfcf303fcf3e03c8c3e00c40000f003cc0cc7c33
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 21742887327
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc0f230f83cc000030000c4f3e
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 21742887347
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc0f230f803100003cc0cc4f3e
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 21742887367
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf8c3ef0f8cf20cc80f23fc80313f33fccf3300000f00ccc0f30331
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fcff333cfcf3f0cff3ef3fbffefccfff3
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 21742887387
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfff3cff3303cc3f3f0ccc3e3cf803100003cc03c8333
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 21742887467
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f2fff00310ff000033f3cfc3ff0c3e
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 21742887487
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc3300c40000ff00f2
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 21742887527
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330f833103c83fc00003c000c4f3e
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 21742887567
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f20fc8ffc0000cfc0ff0031
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 21742887587
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc0f200003fc00c4c3e
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 23022935207
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc0f230f803100003000f34f3e
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 23023015207
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330f83fd03c803100003c00cc4f3e
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 1077319247
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f33cf80f230f803300340310cc43c000000c0033030d
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 117399247
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33330ccc0033300cc30330c3c00cf0003c000000c000c0f0333c0
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc4003dc3cc4cf310fcc43031cc0c400310f3333cccc00c40f31
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c8303ec33c8ccf20f3cb00f2303c8cf3d03cf70f3d003c80cf2
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c3c33f8ccfe0c00f00fe303f8ff3e0fcfb3f3e003f80cfe
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 565399247
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3300cf030cf803e30f8f3e0cf433100f40cc00000c000c40f2
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 1205399247
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf3333cc3fe3cf80fe30cc0f200f433d00c40000f000cc0cc4c3e
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 565439247
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf403dc0f433d333003100000c00330331
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33cfbf3e030fc3e03c8cf230f833e
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 14133383287
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3313cc40cc00c4c3133003c00000c003c00fc0
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0fe0ff803f03c8c3e3fc403d0cf4f3e
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 14133415287
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf803f03c803d0cf4c3e00c4cc00330f000000c000300331
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 15413287287
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3fe00fcf3e03c8c3e03f8cf10cc4f3100c40000f000cc30c4ff1
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 18037287287
noncomputable def c1022tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93d0abe55200002af954093d02be55221540af954800000136070000654d81c000000004024f40000100855000004000000af9540
noncomputable def c1022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x42b7caae851278002ba1042a000ae85127df2aba18551955e590000000228193d0015e592154005796493d1955e5900005f2a281
noncomputable def c1022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290336372040) c1022tll c1022tlr
noncomputable def c1022trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x449e000102ea896557cbe0020015f3580086557cd67a24015f2faa890057cbe00019514e080038002696000f7ca9a59e896557cbe
noncomputable def c1022trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa257ca9f7de8900027dfaa240009f7de895f2a7df042aabe50ac0080002ab7449e2be50ac10a8af942b449eabe50ac0085f2aab7
noncomputable def c1022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71538050059) c1022trl c1022trr
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xabe457ce55700af7ca80010000), (unpackWindows 8 3 5 0x42b5449e890010449f0aa24f40000), c1022t⟩
theorem c1022tll_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tll.values = true := by
  decide +kernel
theorem c1022tlr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlr.values = true := by
  decide +kernel
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290336372040) c1022tll c1022tlr (by decide +kernel) c1022tll_closed c1022tlr_closed
theorem c1022trl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trl.values = true := by
  decide +kernel
theorem c1022trr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trr.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71538050059) c1022trl c1022trr (by decide +kernel) c1022trl_closed c1022trr_closed
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 18485287287
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330c03f300c33e3cf8f0300f833103c80cc00000c000c4c3e
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 18741287287
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c80313f33fccc0c7ccc0f330cc00000cc33333cc
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03ff0cc03f30fccfef3f8c3e33cbcf2f0f8c33
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 19125287287
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcff300fcf330ff8c3333ccf3e03c8c3e00c40000f000cc0cc40fe
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 24885287287
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f833203c8cf2333003100000c00330331
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc0c30cf8f3efcf8cc3
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 53287367
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f8cf230f833e0cc80310cc40cc00000c033300f2
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 245287387
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f830300c400003300f2
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 2869287387
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0f200000cc00c4c3e
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 4149287387
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0f230f830300c8c3200000cc00c7c32
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 10549287387
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0f230f830300c8c3200000cc00c7c32
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 15669287387
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc4303103cc433f1003300ccc0000003c003f000031
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc00c30330c003f003f80ffe033c8303e0fcf80303
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 1845287387
noncomputable def c1033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3300cc33303c000000c0c3033c0
noncomputable def c1033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbf3100c83313f33fcc00c4f31
noncomputable def c1033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1033tll c1033tlr
noncomputable def c1033trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf23ccbf3203cbff2
noncomputable def c1033trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fffe03f8cfef3f8303
noncomputable def c1033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1033trl c1033trr
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tll_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tll.values = true := by
  decide +kernel
theorem c1033tlr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tlr.values = true := by
  decide +kernel
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1033tll c1033tlr (by decide +kernel) c1033tll_closed c1033tlr_closed
theorem c1033trl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033trl.values = true := by
  decide +kernel
theorem c1033trr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033trr.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1033trl c1033trr (by decide +kernel) c1033trl_closed c1033trr_closed
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 3125287387
noncomputable def c1034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fccff33ccc00000cc33303cc
noncomputable def c1034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc323cc8032c3c43f1cfc4c32
noncomputable def c1034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1034tll c1034tlr
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fffef3f8ffe0c0ff3ef0f8f3effcbcf20fc8ff230f8cfe
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tll_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tll.values = true := by
  decide +kernel
theorem c1034tlr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tlr.values = true := by
  decide +kernel
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1034tll c1034tlr (by decide +kernel) c1034tll_closed c1034tlr_closed
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 4405287387
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f2003c8c0f2030c8003100cc4333233330f0cc0333000cc0000000c030330fccc
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f00c0c3303cccfbfc3e0ccfbf33e0f0fbf03e030f8303e333c8fcf2cc0fb3c3e
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 5685287387
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f2f0c83323cc803100c8ccc00000ccf330c32
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3c0c3c30c30f3cfbf3ef3c8c3ef0f8303
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 8245287387
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c3200c4032f0c80cc3330c0c000000cf033ccc
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3ff3e000fc3ef3c8c3e3cf8303
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 10805287387
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323cc833100c8c323333ccc00000c00330031
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff3e0c0c30f30fbc3e03cbcf200f8f3e
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 12085287387
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf2f0c8f32fcc803100c8ccc00000ccf330c32
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f000c303f0f8f3efcf800f
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 15925287387
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00003c00333ccc
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230c8ff10cc4cf1f3c7ff1
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1040tll c1040tlr
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffe0ff8ffe0c0ff3ef0f8f3effcbf3203cbcf230fbcfe
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 17205287387
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f32f33003100000cc3330032
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3030cfcf3ff0f8f3e33cbcf230fbf3e
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 18485287387
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3200c8c32f0cbccc00c40cc00000c03330331
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f330fcc30cfcf3efcfbc3ef3c8c3e0cf8303
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 21045287387
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323cc833100c8c323333ccc00000c00330031
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3030cfcf3ff0f8f3e03cbcf230fbf3e
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 23605287387
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80310cc4c323f33ccc0f300cc00003c03333fcc
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0fcfefff833f03f8f3efcf8c3ef3cbff2f0f8cfe
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 24885287387
noncomputable def c1045tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ff3003100cbccc00000cc3330fcc
noncomputable def c1045tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fc80f20cc8f32fcc8cf2
noncomputable def c1045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1045tll c1045tlr
noncomputable def c1045trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030fcfef0f8f3efcfbffe
noncomputable def c1045trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1045trl c1045trr
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tll_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tll.values = true := by
  decide +kernel
theorem c1045tlr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tlr.values = true := by
  decide +kernel
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1045tll c1045tlr (by decide +kernel) c1045tll_closed c1045tlr_closed
theorem c1045trl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045trl.values = true := by
  decide +kernel
theorem c1045trr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045trr.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1045trl c1045trr (by decide +kernel) c1045trl_closed c1045trr_closed
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 757311387
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f230f80310000cc0033030d
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 2165287387
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cf8c3ef0fbf3e03c80310cc40cc00000c03330cf2
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 8565287387
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff0f8f3efcf80f233c8ccc00000cc00c4c3e
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 9845287387
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff0f8f3efcf80f233c8ccc00000cc00c4c3e
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 11125287387
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3200c8c32f0cbccc00c40cc00000c03330331
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff3e0ccc30f30fbc3e33cbcf200f8f3e
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 16245287387
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c833133c4ff13330fcc00003c00330031
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3fefff83333cfbf3e3fc8c3ef0fbcfe
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 21365287387
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33f3cf8c3ef0fbf3e03c80310cc40cc00000c03330cf2
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 22645287387
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f103c8cf20f30fcc00000cc3330031
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 23925287387
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33ff0f8f3efcf80f233c8ccc00000cc00c4c3e
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 2229287387
noncomputable def c1055tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c03330c03030c00003000cc003c0
noncomputable def c1055tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31ff300310f333cc3f30c31
noncomputable def c1055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1055tll c1055tlr
noncomputable def c1055trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf3333fbcfe30f8f3e03f8c33
noncomputable def c1055trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0ff3ccff3ffcc30f
noncomputable def c1055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1055trl c1055trr
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1055t⟩
theorem c1055tll_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tll.values = true := by
  decide +kernel
theorem c1055tlr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tlr.values = true := by
  decide +kernel
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1055tll c1055tlr (by decide +kernel) c1055tll_closed c1055tlr_closed
theorem c1055trl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055trl.values = true := by
  decide +kernel
theorem c1055trr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055trr.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1055trl c1055trr (by decide +kernel) c1055trl_closed c1055trr_closed
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 4789287387
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cbc32c0c8c3203cbccc00c70cc00000cc3333031
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30ff3cfc0fcc3cf33fccc33330fbc3ecccccf3
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 8629287387
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c33333cc00f00c40f20000c0c0330c3e
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 11189287387
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc0f200000cc00c4c3e
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 16309287387
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff1fffc433f1fc0c40f31fcfc433cc0ff3000cc000000fc0033300031
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f0c3cc3cf33c0fc0ffe3fff83f3e033c8303e3c3f80333
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 21429287387
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfff3f33ccf3e0ccfc3f03c80310cc40cc00000c03330c3e
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 23989287387
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f33f80f230f83cc00000cc00c4ffe
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 1333359427
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f230f80fc0003c0030f0031
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 2613359427
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f230f80fc0003c0030f0031
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 3893359427
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d00cb031f3f003130340fcc3f0c3c0003c00f0f0cfc
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f800fc03ccf2f3c80f230cbc32c3c8c3e
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 7733359427
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f230f80fc0003c0030f0031
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 9013359427
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30340f230f80fc0003c0030f0031
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 10293359427
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0343313037cfc03f0cfc00c4f3c30f3c3c0300000f003f00f303f3c
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cf3e30fbc3efcfbcf2fcc80f2f0cbf0d00c8c323cc803e
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 15413359427
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f8f3e03f8f0d0cc4f3130340f2
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 16693359427
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30fbc3203c803ff0340313034c3c0003c0003f0c32
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 20533359427
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3e3cf8f0d0cc4c0d03c80fc30f0f3c0300000f003f00f300031
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 23093359427
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340f230f80fc0003c0030f0031
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 821399427
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfef3fbc3d00c7c3130f40f2
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 3893439427
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f0f3c03f00c00003c00fc03cc0
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e3cf803e30f4f3d03c8c3e
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 7733439427
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30f8f3e3cf403130f40f23cf3cc030f03000003c00fc000fc
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 9013439427
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30f8f3e3cf433130f40f203f0c3c3cf3f000003c00f300031
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 10293439427
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc433133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcf833e3cf80cf30f80f233cbf3df0f4f3d0ccbc3e
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 14133439427
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f40f230f80fc0003c0030f0031
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 15413439427
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f40f230f80fc0003c0030f0031
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 16693439427
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f40f230f80fc0003c0030f0031
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 20533439427
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cf8f3d00c433130f40f2
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 21813439427
noncomputable def c1081tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x275ba16d8acbc6ed5b62b2f1b80088ac9d6e00222b2f1ba16d8ac0000b6be67237880004200000000040013a80004080000013e672b788000420
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2281000085b4a040098002abc002685b6af0009b56dabc8de2b6aeed2b78adabbb48de2042eed2b78810bbb404ea042eed013aadabbb4
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704677460140) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x453820000b694e0800980085d5002685b5754009b56d5d59d6e85b5716f1bb56d5c5bc6e002171675b80085c5bc6e85b571675bb56d5c5
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4eab6adb7c13a810b6df8de2b6adb7eb78adab6df0000b6adb3e378810b6df000e85b5e58003b56d7960000042db3eb78810b6df
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534230) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56021633) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5b50b6adab021600200010000), (unpackWindows 7 3 5 0x13adef1b827500275bc63788000), c1081t⟩
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  decide +kernel
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704677460140) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534230) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56021633) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 23093439427
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cff00c3cf300000f003f000f00f3c
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffe33f83fefff8c3e03c83f23cf433130f7c3dfcf4f3e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 117319447
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc3ef0f8cf203cb0f2f3c8c0d00c703133f000003f30fcf3f3c0d
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 437319447
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0f230f800300c400d0000c0003f0c0d
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 501319447
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30343313cc403100003c003f0c31
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30c0fe03c8c3e3cfb003
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 1077319447
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c43313034fc00000cc00f000fc
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf03303c8c3e3cfb333
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 1141319447
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf13fc403100003c003f0331
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc3fe03c8c3e3cfb033
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 565399447
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400003f0c3d
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 10293439447
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d33f003100000c003f0331
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3cfbf3e033fc3e03c8cf230f833e
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 14133439447
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4c3d3ff3ffc00c4cfcf3f3c3c0000c3c03f03fc
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccfef3f80f233f7cfd30f80ff
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part078
