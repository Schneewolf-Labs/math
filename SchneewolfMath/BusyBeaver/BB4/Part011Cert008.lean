import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c791M : Machine 4 := unpackMachine4 3009913467
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f403dc0f40013cf3f3c0c04c3c3303cc03c000003003c00fc03c3c
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333ccc3f3c80c3f30ff32f0c8332fcf433dccf4f3d00c80f2
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 5569913467
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3cc030f3c3c3c03f000000c00f000cc0
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf703d30f7c3d3c07f01c004301cc0403d
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c792tll c792tlr
noncomputable def c792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030f0f2f3c80030ccbf32fcf4032f0c80f2
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc03c30f330fcc3003f30f
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trl.values = true := by
  decide +kernel
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 8129913467
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf40010c04f3cf0f033cfcf3cc0fc00cc00c000003003c003c00c3c
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccff3c80f233c80c30cc8032f0c8f3df0f433dfcf7f32
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 9409913467
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf030c0f2f3c80cf0cc8032f0c8f3df0f433dfcf7f32
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 11969913467
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403dfcf00010c04c3d
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3c80030c0ff3200cbc320cc80f2
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 14529913467
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010c04c3c0000c00f003c3c
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fc0f2f0f4032f0c80c3
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 15809913467
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fc0f200cbc32030cc3d0c0403d30f00003003c000007c3d
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 18369913467
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0c0403d30f4c3c0000c00f000001
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fc0c3f0c80f2f00cc3f
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 3009913487
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf00c80f2f00c30100f4c3c0000c000004c3d
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 10689913487
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40010c0403d3300c3c0000c003c00f3c
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc0c0c3f30c0f23cf40320ccbc03
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 15809913487
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0ff00c80f2f00c30100f4c3c0000c000004c3d
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 705913227
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c004c0c00030003003c0c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf03200f703d00c80f3
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 705913247
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0f4032c3cc001c004c0c0000c00f03003d
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 705913267
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc032c0cb0f300f4001c004c0c0000c00f03303d
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 705913287
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc032c0cf0f300f4001c004c0c0000c00f03303d
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 744313367
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c01f00403df0300010000c003033001
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc3ec0c803ec0fbc3e
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 10945913427
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33203ccf3d00f4c3d0cf4032
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 705913447
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0cb03d00c80f3f004001c004c3c0000c00f0f003d
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 8385913467
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dfcf00010cf0c3cf0f0f3c3300f00fc03c000000c000c03cc0
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03cccf2f3c80cf0cc8032f0c8f3df0f433dfcf7f32
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 9665913467
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03cc0f2f3c80cf0cc8032f0c8f3df0f433dfcf7f32
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 12225913467
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d3cf3f3c0004c3d
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0330ccff3200cbc320ccbcf2
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 8449913207
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00c833d3cf433200f4cc000043000000c003c00c3d
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 9729913247
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33301000f4c30100c0703010cc040001c0004300c000003000cc030c001
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cf3033cc0f3003cf00f30033c00f2c03c800320c0f7303dc00c8c0f2
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 9729913267
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3d3c04301cc0403d0004c0c3c30f000000c003303001
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf033f0cfc3cf0f203cccf3cccb0320ccbf3dccf4f3d00c80f2
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 9729913287
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3010cc07330c0000730010c033300c000003000cc000330c
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf4c33d0ccf7333dcc0f4f03d000f4c03d0c0f4033d
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f3033cc00f3303cc30f3033c8ccf2300c800f2303c8c033
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c0ccf3333c3ccf3033c30cf0f3cf3cf30033f30cf
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 9729913467
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03cc0f2f3c80cf0cc8032f0c8f3df0f433dfcf7f32
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 9729913487
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf4333d3ccf7f03df00f4303d00cf4030100007f0010c0f000000c00330000ccf0003d
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33c3ccf3f33ff0cf0033cf0cf0333c0cf33c3cff0f33c0cfc032003c80cf2003ccfcf3
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 12293113207
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc304c001f000400010000300000c0030001
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb303d000cb003d3c307f0c1000f4303d
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccc3333cccccc333f00380333c0ccfc333
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f00cf3033fc0f3003cf00f3303cc00cf
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 12296313207
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00e000c8c00e0c0f4003dc00f7303d3c30430c1cc3040001000003000c0007f0c1
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc033cc0cff03cf00f3303cc00cffcccf33333cccfc333c0cccc3330cccc00f3
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 12299513207
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003b00323003b303dc00f4303d000cbf0c1cc304f0c1c000400000c00000010c304003d
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc033cc0cff03cf00f3303cc00cffcccf33333cccfc333c0cccc3330cccc00f3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 12309113207
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c032c038333330403d0000c000004c3d
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 12315513207
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033f00e00c8c320ccccc100f7c000000c000004c3d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 12331513207
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d000cbf0c1000f4303d0000430c10000030003c000f0c1
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033ff333003cc00cf0cccf3333300fbc03e00cccf333
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 12341113207
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc100f4cc00000c003c00001
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cf03e3cf40320ccb33e
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 12344313207
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c032c0f8333330403d0000c000004c3d
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 21249913247
noncomputable def c826tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x433cc03f303fcc03f0030cc00000300000f0003cc
noncomputable def c826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff430fd3c3f403fd3c0f400fd000f4c03d0c0f4c0fd
noncomputable def c826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c826tll c826tlr
noncomputable def c826trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc03f203fc800f30fff4fffd3cff40ffd33ff40032
noncomputable def c826trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffc00ff0cfcc0ff30ffcc30ff
noncomputable def c826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c826trl c826trr
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c826t⟩
theorem c826tll_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tll.values = true := by
  decide +kernel
theorem c826tlr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tlr.values = true := by
  decide +kernel
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c826tll c826tlr (by decide +kernel) c826tll_closed c826tlr_closed
theorem c826trl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trl.values = true := by
  decide +kernel
theorem c826trr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trr.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c826trl c826trr (by decide +kernel) c826trl_closed c826trr_closed
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 21249913287
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf43ccc000040f010f30003c00000030000c30030cc
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc03f30cfc00ff00fc800f300cf4333d000c80cf3
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 21249913447
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd0c0f4f03d03c043ffc00004003d0cff030fc00ff003c000000300003f000ffc
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff00ffc00ff0c3fc33ff03fc8003200fc83ffd0cff4f3fd3fff400f3
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 21249913487
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03f003fc03f20c0f40032003cc000103c0403c00000030000c3f0003d
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 22536313207
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203380f30f0403d0000c000004c3d
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 22539513207
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc03200380ce0f0403d0000c000004c3d
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 22542713207
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c004c010000c0000040c1
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdc0f4c3df0f7cfd
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c832tll c832tlr
noncomputable def c832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc03303cf0f3c3383cec0c800e033b3ce
noncomputable def c832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ffcfccff300ff0ff
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trl.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trr.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 22549113207
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0ce03cc0320cf4f3d0cc803d00043c13c0000030003003300c3d
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 22558713207
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0403d0f073c13f07c0133040010000c00c007cc1
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0380cefff4032c0c83fdcff4cfd30f7c3df3f4ffd
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccc0f3c3cc333ccccc330f3b3cef0ccf33
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 22568313207
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203f80f30f0403d0000c000004c3d
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 22571513207
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e00cbc323ff4cfd0ff7ffd30f43c100f7c000000c000007c3d
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 22574713207
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd0f0403d0000c000004c3d
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3f303f83fe03ccc3f
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 23809913227
noncomputable def c838tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33030cccc330c00c0000300000c003c00c
noncomputable def c838tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7003d0c0f7c00100007000130004003d
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c838tll c838tlr
noncomputable def c838trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc833f2ccfc8c3f2c00c803f2c0fcbc3f2
noncomputable def c838trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303ffc0f3003cf00f3303cc00ff
noncomputable def c838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c838trl c838trr
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c838t⟩
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tll.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlr.values = true := by
  decide +kernel
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838trl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trl.values = true := by
  decide +kernel
theorem c838trr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trr.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c838trl c838trr (by decide +kernel) c838trl_closed c838trr_closed
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 837113207
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4c01f00400100030003003001
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc0e00cb03230380f3
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 840313207
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3303bc0ec3cc03dc0f40010000c00c004032
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 843513207
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc0ef03b0f300c803dc0f40010000c00c007032
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 11086713207
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0cb333d000c8033d0c0f7303d0ccf400010f300fcc00c30000000c000f0003c300003d
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf333ccc0f3033cc00cf300cc330eccc38300e0cccb3332cc03800f3
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 21326713207
noncomputable def c843tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x13000a76db5837cd00002a9d0000400002aad00000000022014e60d00abdb78ce60d00abdb7803e0d00002a9d4e60d00053b780000f00abdb400260d00053b786f9a70000010000000000001007c1a7000001000008b00000100ce60d00053b78
noncomputable def c843tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x13900a7686e0273900a7686ece60d00002f4e000040000058a4e60d00002f4e0000f0000285603e0d00000382ce730157b6db500000157b6dbd02730157b6db54e73000a76db5ce73000a76db54e730157b6db5837cd00000382
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 43087122886069) c843tll c843tlr
noncomputable def c843trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x13914edbcc3cc1be00055eb70000914edbcc30000000055793001f00000068bcc1be0000068b001f000055eb7ce60d00055f76ce739157b686e0260d00055f7602739157b686ece73900a7686e00009157b686e4e739157b686e00000af6db483
noncomputable def c843trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x4e73000abd6dbce73000abd6dbce730000536db02730000536db4e730000536db0013000abd6db4c1be000029d74e739af6dbcc3ce739af6dbcc300139af6dbcc34e73914edbcc3ce73914edbcc302739af6dbcc3cc1be000029d7
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 43126117743811) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1380131916965998) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xabd157b600a7600055000530000200000), (unpackWindows 19 4 5 0xcc1bece7394e7390273900139ce7304e73002730001f0001300000f837cdce60d4e60d03e0d0260d000090000400000), c843t⟩
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 3) c843tll.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 3) c843tlr.values = true := by
  decide +kernel
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 3) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 43087122886069) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 3) c843trl.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 3) c843trr.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 3) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 43126117743811) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 3) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1380131916965998) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 22606713207
noncomputable def c844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1ff043c13307cc1cf070010307c000000c0000070c1
noncomputable def c844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800e00c8c32c03b3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c844tll c844tlr
noncomputable def c844trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f300cf033c3cf3ce3f3bccec338cce0f3bfce
noncomputable def c844trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03ffff3cfccff300ff0ff
noncomputable def c844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c844trl c844trr
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c844t⟩
theorem c844tll_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tll.values = true := by
  decide +kernel
theorem c844tlr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tlr.values = true := by
  decide +kernel
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c844tll c844tlr (by decide +kernel) c844tll_closed c844tlr_closed
theorem c844trl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844trl.values = true := by
  decide +kernel
theorem c844trr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844trr.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c844trl c844trr (by decide +kernel) c844trl_closed c844trr_closed
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 25166713207
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403dc0f40010000c00f003001
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3bcce3f3bc0e00c8c323038cce
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 853113447
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf004001c004c01c0f0c3c0000c0000f3c3c
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc0ec0f4032c0cbc0e
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 8549113207
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1fc00cc0f3003000000c00f000f00
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03cc03230f433d3cf4332
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 11109113207
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc00004f000000c00f003f00
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cc3320cf4f3d00c8c3e
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 872313207
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3f0fb03230f80f3c0f7c0100f40010000c00c004032
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 22635513207
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8c3efff43fd3ff403230f43c100f7c000000c000007c3d
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 23915513207
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f03e000c8f032fc0c8003d3c0f7f00000000300000007f03d
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fff3fe003cc30ff00ff833fe0c3f8f0fefc3f8f3fe
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 25195513207
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbc3d00cbc32000403d0000c00f000c3d
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff03cc3f3f3f8ffefff80ff
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 11118713207
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fbf03e000cbf0320c0f8003d3c0f7f00000000300000007f03d
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3c3cff0f30c33ff033003cff33e0ccf8f33e3c0cc30f3
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 22638713207
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd00c83fd33f7cfd3ff7c3d00f4c3d00040003003c000f040fd
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fcfc3303cc3fe03f8cfe3ff8c3f
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 23918713207
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323c0f7f03d000c80001000003000fc000003d
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff003cc30ff3c3fff3fe00ff833fe3cff8f033
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 25198713207
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e33fbc3d00cbc32000403d0000c00f000c3d
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc0f30fcccff
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 885113267
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c0c3c300c00000c003c030c0
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4f0100f43013330001c007301
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e03cb0f200f8332ccf4032c0cb332
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3ccf3ef0f833eccfbf3e
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 891513227
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc333300c0000c0000300cc
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc803dc0f4001cf30fccff33001
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8c3ecfc8ff2ffcbc3e
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfffe0ffb3fe3ff80f3
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 891513247
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcb03dc3f73fd3f300010000c00333003d
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfffe03cccf3f3f83fef0f80fe33f8ffe
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 891513267
noncomputable def c860tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4fccff30ccc0000c00f033ccc
noncomputable def c860tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb03200f703d00c8cf2
noncomputable def c860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c860tll c860tlr
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cfffecff8ffe03cfcfec3f8cfef0fbff2c0f8c3e03f83fe
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tll_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tll.values = true := by
  decide +kernel
theorem c860tlr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tlr.values = true := by
  decide +kernel
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c860tll c860tlr (by decide +kernel) c860tll_closed c860tlr_closed
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 891513467
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc803d00c8ffc0000c0033f0001
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffefffbcfef0f80fe33f83fe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 8574713207
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f80320cc8f3e00f4cc000043000000c003c0033d
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 2177913207
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4c01f00400100030003003001
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303f0f300cb03203cccf3
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 4737913207
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33cc0f3c3cfcf300c803dc0f40010000c00c007032
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 8577913447
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf004001c004c01c0f0c3c0000c0000f3c3c
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3c0f4032c0cb0f3
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 8577913467
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x100f4cc0f30003c0c00f000000c00f003f00
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f30c83320cf4f3d00c8f32
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 11176313207
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032c004c010000c000007c01
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3c0f8c3ef0fb0f3
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 11179513207
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc0000403d3c03f000000c00f000cc0
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f0cc8f323cf403230c803e
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 17592313207
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fff40320ff4cfdf3f4ffdf0f403d30f7c000000c0000040fd
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fcfffe03cfcfef0f8cfe3ff8c3f
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 21377913447
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4303d3c0f40f010fff00001000f433fc0c3f003fc03f0000000c00003c0003f00ffc
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0cffc0fff0c3fc303f003fc03ff03fc8003200fc83ffd0cff4f3fd3fff400f3
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 23957113207
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03380320cc80f300f4cc000043000000c003c0033d
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 23979513207
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc0fbf032000c8f0320c0f8003d3c0f7f00000000300000007f03d
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff003cc303f0c3fc33fe3cffbf0fe0c3f8f0fe00ffbf3fe
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 1025913227
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0cf000c0c300cc00c0330000030003000f00
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4032) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf4f0100f703d30043013f30001c007301
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3f203cf0f303cb0f2c0c8332ccc83f2
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4032) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 1025913247
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f400fd03c043fcc00004003d0cf3030cc00f3003c000000300003f000fcc
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc03f3003cc30f30cfcc003200fc80ffd00ff4c3fd33ff40ff2
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 1029113267
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30303c0cf00fc03c000c00000c000c00cc0
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c04001c0043010f333cc3c300cc3330fcc
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f200cb032c0f433dccf4332
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3ce03cf0f3033b0cec03830ecc383ce
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 1032313267
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc0f30fc03030f0c33003c00000c003c033c0
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf40c10f0403d0c073013f30001c004f01
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200380f2c3c83f2c0c833203f43fd00cb332
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcc0f3c3cccf3c3383ce0c3b30e033b3ce
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 1035513267
noncomputable def c877tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330fc03030f0c33003c00000c003c033c0
noncomputable def c877tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcc04f0100f7001cf30fcc0004301
noncomputable def c877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c877tll c877tlr
noncomputable def c877trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f20fcb3f20ccb332ccf4032c0c80f2
noncomputable def c877trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf380f3c3cf0ce0c3b30e03383ce
noncomputable def c877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c877trl c877trr
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c877t⟩
theorem c877tll_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tll.values = true := by
  decide +kernel
theorem c877tlr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tlr.values = true := by
  decide +kernel
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c877tll c877tlr (by decide +kernel) c877tll_closed c877tlr_closed
theorem c877trl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877trl.values = true := by
  decide +kernel
theorem c877trr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877trr.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c877trl c877trr (by decide +kernel) c877trl_closed c877trr_closed
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 1045113267
noncomputable def c878tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30303c0cf00fc0cc00f000000c000c00cc0
noncomputable def c878tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04c010c073013f3000133303cccf33001
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c878tll c878tlr
noncomputable def c878trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb33203cb0f200cb032c0f433dccf4332
noncomputable def c878trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf380f3c3cf0cec03b30e03383ce
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c878t⟩
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tll.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tlr.values = true := by
  decide +kernel
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878trl.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878trr.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 1048313267
noncomputable def c879tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330fc03030f0c33003c00000c003c033c0
noncomputable def c879tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0c073013c07001cf30fcc0004c01
noncomputable def c879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c879tll c879tlr
noncomputable def c879trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320cf733d00c8332
noncomputable def c879trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf380f3c3cf0cec03b30e03383ce
noncomputable def c879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c879trl c879trr
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c879t⟩
theorem c879tll_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tll.values = true := by
  decide +kernel
theorem c879tlr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tlr.values = true := by
  decide +kernel
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c879tll c879tlr (by decide +kernel) c879tll_closed c879tlr_closed
theorem c879trl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879trl.values = true := by
  decide +kernel
theorem c879trr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879trr.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c879trl c879trr (by decide +kernel) c879trl_closed c879trr_closed
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 1054713267
noncomputable def c880tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300cccf00fc030330c03300f000000c0003003c0
noncomputable def c880tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f433dcc04f0100f4001c0073cc33303cc3f30301
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c880tll c880tlr
noncomputable def c880trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30ecfc800ec0380f2c3c833200cb032ccc83f2
noncomputable def c880trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf3ccccf3303cf03330cf3cec3383ce00cc333
noncomputable def c880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c880trl c880trr
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c880t⟩
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tll.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tlr.values = true := by
  decide +kernel
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880trl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880trl.values = true := by
  decide +kernel
theorem c880trr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880trr.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c880trl c880trr (by decide +kernel) c880trl_closed c880trr_closed
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 1061113267
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc03030cc00000c003c003c0
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0c073013c040010f333cc3f33001
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320cf733d00c8332
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cff80f3c3cf0fec0fb33e03f83fe
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1070713267
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11688806929000795c4d24001e5700000002201011201468d089a000b93c000000004000448000100000028b4402529000795c
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x145a4e52b8000383a4ae0000e0d347800058ba4a40002e793490000bae000800012280020a2d48a94a40002e7889a00027c6
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536881317) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa228b40010000), (unpackWindows 7 3 5 0x44d1349525294a402240020000), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536881317) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1077113267
noncomputable def c883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc03030cc00000c003c003c0
noncomputable def c883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0c073013c040010f333cc3f33001
noncomputable def c883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c883tll c883tlr
noncomputable def c883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320cf733d00c8332
noncomputable def c883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cff80f3c3cf0fec0fb33e03f83fe
noncomputable def c883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c883trl c883trr
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c883t⟩
theorem c883tll_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tll.values = true := by
  decide +kernel
theorem c883tlr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tlr.values = true := by
  decide +kernel
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c883tll c883tlr (by decide +kernel) c883tll_closed c883tlr_closed
theorem c883trl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883trl.values = true := by
  decide +kernel
theorem c883trr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883trr.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c883trl c883trr (by decide +kernel) c883trl_closed c883trr_closed
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1080313267
noncomputable def c884tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330fc03030f0c33003c00000c003c033c0
noncomputable def c884tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04f0133043c1c004301cf30fcc0007301
noncomputable def c884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c884tll c884tlr
noncomputable def c884trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8332ccc80f2ccf403200f703d0cf7032
noncomputable def c884trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3fe03cf0f303fb0fecfcb03eccf83fe
noncomputable def c884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c884trl c884trr
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c884t⟩
theorem c884tll_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tll.values = true := by
  decide +kernel
theorem c884tlr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tlr.values = true := by
  decide +kernel
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c884tll c884tlr (by decide +kernel) c884tll_closed c884tlr_closed
theorem c884trl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884trl.values = true := by
  decide +kernel
theorem c884trr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884trr.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c884trl c884trr (by decide +kernel) c884trl_closed c884trr_closed
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1083513267
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f40f01000f7f3cc0cf30f3cc00004f0ccfc03030cc00f0000000c00330003c033f0cc
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3003ccf0f3303f8c03ef00fbc0fe3cfc803f20cfc8f0f2f00c830f2fc3cbf3f2
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 1086713267
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330fc03030f0c33003c00000c003c033c0
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0100f703dc004301cf30fcc0007301
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf83f2cfcb03eccc80f200cb0320ccb0f2
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3c3f83fecffb0f3
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 3585913287
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d200001026904000299d62e829bed000000002201000137888040458053a3c5b16014e8f00458000100000000004020838000100000029bc4008ba0a6fb40
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8ba000284f62e8000a13d8b60a6f5da0000014de4d74800537a3000800016280020a6f58a011737d99456c5cdf6651a4100000e088b60a6f5da
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536881581) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629bc0010000), (unpackWindows 10 3 5 0x18ba11745d20c5b08b62d8b011748200020000), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536881581) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 4865913287
noncomputable def c888tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e27cd100043804f82c010f343e0b000009eb100000000004000438000100830e000040000021eb100
noncomputable def c888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c180009e740003d6220100080009e760c3cd0f84c010e87cd1020c3a1f3440830e013e1300000002201
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2251512820800) c888tll c888tlr
noncomputable def c888trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13d64cf0609f33a23c1887cce8800209eb38a3c18f9a1e74002000038a3c180000e2800221eb38a
noncomputable def c888trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61e0f9a18fd878000263f21e0f9a18fd8784d0f9b321e0013e6cd878004f9b321e1343e6cc878000263f
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80803219) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 602310557) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x21f313e7343c027a1eb13d6f9a00010000), (unpackWindows 7 3 5 0xc3c08781e0c830e021c0020000), c888t⟩
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tll.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlr.values = true := by
  decide +kernel
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2251512820800) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trl.values = true := by
  decide +kernel
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trr.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80803219) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 602310557) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 11265913287
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc03303cc00f00f000000c00f003f00
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f430100f4fcc3030f0c3330001
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0f20fc83323cf403230c8f32
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cfc33f00f03cf0f3cfcf30f
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 16385913287
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2914000299d0008000a6b40000002201000136888057488000409000029b44000458053a34000000004022838000100011600004008ba0a6dc44
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d30013f7bd74c0053bb722e8000a33d74c004fddf000829b56280000053693a62e0009f3691400003820008000162974880536a3
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2855482173373) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629b40010000), (unpackWindows 7 3 5 0xba608ba2e91011748a00020000), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2855482173373) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
