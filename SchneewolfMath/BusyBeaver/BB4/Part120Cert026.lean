import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2529M : Machine 4 := unpackMachine4 3820889537
noncomputable def c2529tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303c03fc03ff00c0f003f0000c03030cc0c033f0
noncomputable def c2529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff00ffc33ff033fc303f330fc30ff333fc
noncomputable def c2529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2529tll c2529tlr
noncomputable def c2529trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c0fd30ff4c03d003040fc1000f400fd
noncomputable def c2529trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3c3033000f803fe03ff800cf
noncomputable def c2529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2529trl c2529trr
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2529t⟩
theorem c2529tll_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tll.values = true := by
  decide +kernel
theorem c2529tlr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tlr.values = true := by
  decide +kernel
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2529tll c2529tlr (by decide +kernel) c2529tll_closed c2529tlr_closed
theorem c2529trl_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529trl.values = true := by
  decide +kernel
theorem c2529trr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529trr.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2529trl c2529trr (by decide +kernel) c2529trl_closed c2529trr_closed
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 3821089217
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe000803e03f8c33
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 3821249217
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00f0c3c3001
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe00f400200fb0fe
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 3821409217
noncomputable def c2532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe000803e03f8c33
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2532t⟩
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 3821569217
noncomputable def c2533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff0c004cf000c00f0c3c03f0
noncomputable def c2533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403d0f073c13f0703d
noncomputable def c2533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2533tll c2533tlr
noncomputable def c2533trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300ccc3303cc3fe00f80fec3fb3fe
noncomputable def c2533trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cfcfccff3303f0cf
noncomputable def c2533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2533trl c2533trr
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2533t⟩
theorem c2533tll_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tll.values = true := by
  decide +kernel
theorem c2533tlr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tlr.values = true := by
  decide +kernel
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2533tll c2533tlr (by decide +kernel) c2533tll_closed c2533tlr_closed
theorem c2533trl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533trl.values = true := by
  decide +kernel
theorem c2533trr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533trr.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2533trl c2533trr (by decide +kernel) c2533trl_closed c2533trr_closed
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 3821889217
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c300100c303003c00c1
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cfc0f80fe00f400200fb0fe
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 3822049217
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00f0c3c3001
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe00f400200fb0fe
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 3822209217
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43c1cf04fc1c0040c100c00f0c3c30c1
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cfc0f80fec008c0200fb0fe
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 3822369217
noncomputable def c2537tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304ff0c0040c133c03f000c00f0c3c33f0
noncomputable def c2537tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3f43fdcff703dcf04fc100f40fd
noncomputable def c2537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2537tll c2537tlr
noncomputable def c2537trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc3303cf0f3cff803303fb0fe0ffb033
noncomputable def c2537trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cfcfccff3303f0cf
noncomputable def c2537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2537trl c2537trr
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2537t⟩
theorem c2537tll_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tll.values = true := by
  decide +kernel
theorem c2537tlr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tlr.values = true := by
  decide +kernel
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2537tll c2537tlr (by decide +kernel) c2537tll_closed c2537tlr_closed
theorem c2537trl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537trl.values = true := by
  decide +kernel
theorem c2537trr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537trr.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2537trl c2537trr (by decide +kernel) c2537trl_closed c2537trr_closed
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 3822689217
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f4fc100f43c103070c1cf04ff00fc33f0c3c003030c00f033c3001
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfc33cccf303f3fe30cc0cfc3f803e03fb3fdc3f43fd00c83fe
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 3822849217
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c004c0100c00f0c3c00c1
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe00cb03200fb0fe
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 3823009217
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c0040c100c00f0c3c30c1
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cf00f80fe00c8c32f0cb0fe
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 3823169217
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe00c803e03f8c33
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 3823489217
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe00c803e03f8c33
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 3823649217
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00f0c3c00c1
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0fe00c803e03f8c33
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 3823809217
noncomputable def c2544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0073f03fc0cf000c00f0c3c03f0
noncomputable def c2544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff703dc3f4fc1c3043c1cf0403d
noncomputable def c2544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2544tll c2544tlr
noncomputable def c2544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8ff200f83f200c80f2c3cb3f2
noncomputable def c2544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f0cf333cc0f0ffb3fe30cc0cf
noncomputable def c2544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2544trl c2544trr
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2544t⟩
theorem c2544tll_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tll.values = true := by
  decide +kernel
theorem c2544tlr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tlr.values = true := by
  decide +kernel
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2544tll c2544tlr (by decide +kernel) c2544tll_closed c2544tlr_closed
theorem c2544trl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544trl.values = true := by
  decide +kernel
theorem c2544trr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544trr.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2544trl c2544trr (by decide +kernel) c2544trl_closed c2544trr_closed
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 3823969217
noncomputable def c2545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff0c004cf000c00f0c3c03f0
noncomputable def c2545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403d0f073c13f0703d
noncomputable def c2545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2545tll c2545tlr
noncomputable def c2545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330cc0f3c3cc3fe00f80fec3fb3fe
noncomputable def c2545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cf3fccc0f033cccf
noncomputable def c2545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2545trl c2545trr
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2545t⟩
theorem c2545tll_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tll.values = true := by
  decide +kernel
theorem c2545tlr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tlr.values = true := by
  decide +kernel
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2545tll c2545tlr (by decide +kernel) c2545tll_closed c2545tlr_closed
theorem c2545trl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trl.values = true := by
  decide +kernel
theorem c2545trr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trr.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2545trl c2545trr (by decide +kernel) c2545trl_closed c2545trr_closed
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 3821905217
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080fd0ff403d00c0330030433d
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 8940801217
noncomputable def c2547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3333ccff300f833e00c03300304c33
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2547t⟩
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  decide +kernel
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 10220961237
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c000c0c040c2
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 10220961257
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c200f8c330c040c100c000c0004002
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 10220961277
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e30cc0c100c000c0c04002
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 10220961297
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20c040c100083cc00c000c0330001
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f300f803330cc3f3
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 10220961337
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c000c0c040c2
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 10220961357
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c200f8c330c040c100c000c0004002
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 10220961377
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e30cc0c100c000c0c04002
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 10220961397
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80c103083c203303cc00c000c0c30301
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f33fcc0cf3ccc0f300ccc330ccccf3
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 10220961457
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf30cc0cfc30b002030803e03073013c04c0100c003c0c070c1
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 10220961477
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c303000f3301
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc33033c03e30080c2c30b03e
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 10220961497
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c003c0c040c2
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 10220961557
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c003c0c040c2
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 10220961577
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c003c0c040c2
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 10220961597
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3033cc330f0803e03cc30103040fc00c003c0ff00c2
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 10221129217
noncomputable def c2562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc00d00c030103040c2
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2562t⟩
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  decide +kernel
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 10221281217
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c3303040300c040c2
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 10221761217
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f80c20f0830100c0330030433e
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 10222561237
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc33033c03e03cb0f2c0fb0c13c040c10c04030c0c0c0ccc04cc1
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 10222561337
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c803e30cc30100c000c30300c1
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 10222561377
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c0c0c0c040f2
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 10222561597
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c0c3c0c040f2
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 10222729217
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc33033c03e03cb0f2c0f8cc103070c1cc04030c0c03013c04c0d
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 10222929217
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0cc3f3e0c0cc3c3e0c0f80c3e0ccf80cf203c3400f2003040030030c0030100c34003e
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0f33c33cf0c33cfff30033c0ccf3f3ccff333c3ccf3333f0cc33330fcccf3f3
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 10223009217
noncomputable def c2571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf4003d030f4033d00c0400c1000c000f0033c003c1
noncomputable def c2571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc3f3e003f80cfe030f83c3e033c8003e0c0f8333e
noncomputable def c2571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2571tll c2571tlr
noncomputable def c2571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf0f33f3ccf3f33cccc3f330f0ccfc330ccccff33
noncomputable def c2571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0333c3ccf0cf3c00cf0f03c330f0fc3c30cf
noncomputable def c2571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c2571trl c2571trr
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2571t⟩
theorem c2571tll_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tll.values = true := by
  decide +kernel
theorem c2571tlr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tlr.values = true := by
  decide +kernel
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2571tll c2571tlr (by decide +kernel) c2571tll_closed c2571tlr_closed
theorem c2571trl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571trl.values = true := by
  decide +kernel
theorem c2571trr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571trr.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c2571trl c2571trr (by decide +kernel) c2571trl_closed c2571trr_closed
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 11501121217
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cc0cf0c08030030403e
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 11502577217
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33033c3320f3403200f80c10034cf000c0c3000040cd
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 11502657217
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd30f7c3dc3f7c010304cf000c0c30f3c30c1
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cffcc803e30cc332cccbffdcff4ffdc0c8f32
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 11502721217
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0fbf3200f8c33cccbcc10ccb0c100c00c13304f32
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 15341761257
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03e000803e30cc0c1c304c0c00c3030c004cc1
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 15342241277
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f8c3303040303033002
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 15343681277
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfffff83fe3ff8c33f3cb03233cbc0c00c0c0c030403e
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 15343841277
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcc3333cf0ff00fb0c1c0c8ccc00c0c0c030703e
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 15340865437
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80c13337ccdf0f0cfc00c3c3030f3cfc
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3ffccf33cfbf3e30cfcf3
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 15340945437
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfffff83fe3ff8c33f3f40c133f4c3c00c3c30f0f003e
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 15342241457
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc3303fc0c1c00bc3c00c0c3cf00403e
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 15343681457
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffffe0ff8ffe30cfcf2c0c8cf2f00403030f3c3c030403e
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 15341441477
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc0200fbc3e33f3cfc00c0c3cf0f00c1
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0cccf3f3cccff
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 15340801537
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff00ffc3c3f003fc0cff0f03c003f00ff0000c003f00c0f030fc
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3033003fc30ff000f803fe3fff000c103f040ffe
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 15340865577
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfefcf80fe0cfbccd00f8f3e0304cfcf3f0c3c00c3c30f0f0ccd
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fccf3f3cfffe0ff8ffe30cfc3f
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 15340945577
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbcfd00f80fef0f00c100c3c3030f0cfd
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fcc330ff8ffefff8c3f
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 16620993217
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f30cccf303fc03e3337002c30403030040c13037033
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 16622593217
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334ccd03070c100c0c303004c0d
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fc0ccc3333cf03f
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 16620849437
noncomputable def c2590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c2590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3333ccff300f833e33343cd3f34c33
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2590t⟩
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  decide +kernel
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 16620889297
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcf330cccf303fc03e33f7cfd0304030f0c3c0c30f7033
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 16620889537
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff00ffc0fff0f3fc00ff033fcfcff0f0fcfc0f030fc03fc000303c0c3f0303c0f3f0fc
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc30ff0cffc303300ff80ffe003fcfffd3c3f4f3fd3c0f400c103f04303d0c3f4003e
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 16620929337
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43cc00c033003300c1
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3300f833e30cccf3
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 16620929437
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e30cccfdfff00c130f7cfd
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 16620929537
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04303d03ff03ffc0030430fc00ff00ff0000c003f0003f033fc
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3033003fc30ff000f803fe3c3f4f3fd3fff40ffe
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 16621097217
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcf04fc1ff070c100c3c0103043c1
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0fec3f700200fb0fe
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 16622697217
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73c13f07fc103070c100c0c30f0043c1
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0fec3f703200fb0fe
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 16621905217
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfef0008003e3c3f7f03d0c3f7f0fd0c0f7f00100307f030000c0f0303c004f03d
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff003fcf03ffc0fc30ff0c0ccf3fefcff803fe3c3fbf0fe0cff8303f
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 16623505217
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fff70320ff7c3df3f4ffd0f07c010307cf000c0cf00fc0c3d
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3f03ffcff30ccffefffbcfe03f8cfe0ff8c3f
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 21740825257
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c3fc003e00ff83033003040fc1000c003f000f3000cd
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 21740905257
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c3fc30330c0f803fe3c0cc0fc1003f403cc000c003f000304003e
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 21741121377
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03fccff30cc0fe0ff8c3f0c080c10f040cc00c03f00f3003e
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 21742881377
noncomputable def c2603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c03f00333ccc
noncomputable def c2603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf803e0cc8cf23fcbc3e
noncomputable def c2603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2603tll c2603tlr
noncomputable def c2603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3ccc33f3f83fefffbc33
noncomputable def c2603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2603trl c2603trr
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603tll_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tll.values = true := by
  decide +kernel
theorem c2603tlr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tlr.values = true := by
  decide +kernel
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2603tll c2603tlr (by decide +kernel) c2603tll_closed c2603tlr_closed
theorem c2603trl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trl.values = true := by
  decide +kernel
theorem c2603trr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trr.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2603trl c2603trr (by decide +kernel) c2603trl_closed c2603trr_closed
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 21740865437
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf8ccdf3340c13ff3ffc0f07cfc03f0cfc30f0030f0c03f0f0f03fc
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff03ffff330fccfff3ccc3333cc0fe3cfbf3e0ff8ff3
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 21740945437
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30fc0fff3fcffefff80fef3f403e0ff8c33
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 21740825457
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc00ff303fc3033300f803fecc0cc0fcd03f0430cd00ff0003000fc033f000304003e
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 21740905457
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f400c103f0430fd0cff0f3fc000c003f000ff3f3fc
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc00ff0c3fcf0ff00ff83033000f8f03efc0fbf033
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 21740801477
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80fe00f80c10f04c3e3ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fc0fff3fcc33f0ccffef3f83fefff8c3f
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 21742881577
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f043f233f03fc00c03f003f0ffc
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff30ffc3f0ff8ffe30cc0ff
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 23020977217
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff00f80fe30cc00d03340c100c00010f04002
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 23022577217
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc0fe00c803e30cc3c1003400100c0c3003040cd
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 23021057217
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcf04fc1ff070c100c3c0103043c1
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0fec3f700200fb0fe
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 23022657217
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73c13f07fc103070c100c0c30f0043c1
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0fec3f703200fb0fe
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 24302561277
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0fbff200f8c33cfcb0c10fcbccc00c0ccc0304ff2
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 24302561477
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfffe30cc0ff0ff803ef0f80c100c0cfc0fc8ffe
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
