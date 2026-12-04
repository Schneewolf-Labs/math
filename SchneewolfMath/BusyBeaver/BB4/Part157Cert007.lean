import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c792M : Machine 4 := unpackMachine4 517788997
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10e56a9aa3403940a6a930002d3538a0439400028d10e5029aa34000a001e280a8c800d8a000000000600000535318003940002870a8cd34d8a0
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x151aa7736400000f17150001a9c5c54054029dcd90001a98ca04002800040d2a2c0053ba0a8b5354ee80000000ca04002d35340d
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61583501900) c792tll c792tlr
noncomputable def c792trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a1c00355180006a9a9ba0151aa6a6e8007000754601500000e08000029a9ba0151a6c5d94a8c80144752a334d511d4054029a9ba
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a1d4d534ac0070014d2b2a1c00534ac0075354d2b46500001b49194029a6d2001d4d4d518054029ab4e0151aa6ad391946a9a6d2
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723520902470) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22550353765) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6a9a05354d5000a5353a69a00340038000), (unpackWindows 6 3 5 0xa8c950e001c02a00028000), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61583501900) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792trl.values = true := by
  decide +kernel
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723520902470) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22550353765) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 581788997
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703203380f100c0cf00030c0d
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 837788997
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3ce00ccff230c8cf203383cd03c4c0d033003033c000c0f33032
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 901788997
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc3c4c0d0f3400c00c0cf0f3c00f1
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cf0ceff370320338033
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 1029788997
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cf000330f000c00f033c00f1
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033c0380cec338fcdff343cd3337ccdcf37032
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 1157788997
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf34300d0f03400f1c3c3003cc03fc70c0cc00300c0c00fc000300c3c03cf0000300f0c
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33030cccc33000cc0cce33338c0330033830f2033c8cf32300c8cc32003c8c0ce
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 1221788997
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c343cc03c4c0d003030c00c0cf03fc00cc
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f3cfc80cec0cb332c3c83ce
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 69789097
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7cf000c303033c003c
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0c80cec338fcdf0343cdcf37fcd
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 133789097
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403c00c0cf0f3c3031
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0cec33bfcd0f373cd3f37032
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 197789097
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f3703203380f100c0cf000f0c0d
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 261789097
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300c0cecf37032000f0f1303403c00c0cf003c43cd
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 389789097
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f3703203380f100c0cf000f0c0d
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 453789097
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc7cf000f30f000c00f033c00f1
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce300f00e00cb032033b3cd3f37ccd3034ccd0f37fcd
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 517789097
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03200380ce03c4c0d00c0cf000f03cd
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 709789097
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338c33c0c83cdcf3700e30340f1c3c4cf000c3c3000f0ccd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 773789097
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0cec33bfcdcf34fcdc0c8c0d03c70f100f003033c3cf0f0c43cd
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 901789097
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf0ce30cf0323f37fcd03383cdc3c4c0d00f003033c3cf003c73cd
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 1093789097
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30cc3cdc0c800e03c4c0d00c0cf000f00cd
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 1157789097
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f3703203380f100c0cf000f0c0d
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 389789197
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340fc0ff00f13fc003c00c033033c033c
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303383ce030f0f20f37032cccb3f2
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 517789197
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca180057ba00e56abaacc4395aaeab300e502baacc2a335d4e28328cd7538a043940aeab3328c80078a0000a001e280a8c80078a003940002a700000000180ca180000600000575318043940002a70002d7538a0
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5400f176501500af73640546abdcd946500af72c40006a717154650000f2c51946abdcb1000b5d4d034002800040dca3200010340000003281ca195d57ba0a8b5755ee80001a98ca0400000f1715
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724507385576) c812tll c812tlr
noncomputable def c812trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x700075460151aaea6e91946aba9ba46500aea6e800002ba9ba01500aea6e80006aba9ba01500000e08a8cd755475ca335d551d4a8c80154750151a9c5d951946a71765ca3200551d51940000382
noncomputable def c812trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32875755d2b001d5d574aca875755d2b2a1c00574ad1946aba656001c00574af2870015d2b4650000195805402bab4e0151aaead38a875753546ca1c001d5180075753546ca1d5d4d51919402ba656
noncomputable def c812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723433583942) c812trl c812trr
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1207960541029) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1aae815d5755002b5d4c0038000), (unpackWindows 9 3 5 0x65192a339438a87000e465002a00028000), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724507385576) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812trl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812trl.values = true := by
  decide +kernel
theorem c812trr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812trr.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723433583942) c812trl c812trr (by decide +kernel) c812trl_closed c812trr_closed
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1207960541029) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 581789197
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c343fc03c4c0d00f033c00c0cf03fc00fc
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c3cfc80cec0cb332c3c83ce
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 1029789197
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f10ff00f10fc403c3fc3ff00fc003033c3cf0cfc00fc
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf3cec3383ce03cf00eff37032cf34ccdf3343cd3f340ce
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 1157789197
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3433cd03fc70ffc003c4300dc0ff3003cc03f00ff0000c030f0000f00ffc
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcccff3303cccfce003ccc3f3303383ff20033833f2300c803f203fc8c3ce
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 1221789197
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0ce0f370320f383fc03c403c00c0cf003f0c0d
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 1295388817
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0320338c0d00c0cf003c43cd
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 2575388817
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c403100c0cf0f3c0c31
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec33bfcd0f373cd3f37032
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 3919388817
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 4367388817
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 4559388817
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f033800ec03b0ce00c8fcdff343cd3337ccdcf37032
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 5007388817
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334c0d3334ff1c3c43f1cfc7ff1
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380f2c3c8032cf34fcdff37032
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033f3ce033b0ce0f38033
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 5199388817
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0c80ce000cc0d00c0cf003c43cd
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 5647388817
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 5839388817
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00fc0c800e0338c0d0334cf000c0c3003c43cd
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 6287388817
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf334c0d3334ff10fc73f1ffc40f13fc3ff00fc003033c3cf0cfc30f1
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cfcf3b0ce0f38033c0380f2c3cbfcdcf34fcdc0c80ce
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 7695388817
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0320338c0d00c0cf003c43cd
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 8975388817
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100c0cf0f3c3031
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec33bfcd0f373cd3f37032
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 10319388817
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 10383388817
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f130c7cf000c70f000c00f033c3c31
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c0cec0cb00ec338fcdff343cd3337ccdcf34032
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 10447388817
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 10511388817
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 10639388817
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4cf1f3c73f103c4cf0f3c00f000c3030c3c30f1
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f033b032c03b0ceff373cd3f37ccdf034ccd0f34032
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 10703388817
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7c3103c43f1c0c7cf000c70f000c00f033c0c31
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f033b032c03b0ceff373cd3f37ccd3034ccd0f34032
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 10767388817
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 10831388817
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0030c00c00ce300c8c00ec000c03cd0c03430cd003c40030003c030f000fc40032
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 10959388817
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f033800ec03b0ce00c8fcdff343cd3337ccdcf37032
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 11023388817
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cf030c70f000c00f033c3c31
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c0cec0cb00ec338fcdff343cd3337ccdcf34032
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 11151388817
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d3334ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33003c033033b0ce30cc032c0c8fcd0f373cdff3700e
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 11279388817
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 11343388817
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 11407388817
noncomputable def c842tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c842tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd3034f0dcfc4ff1ffc4ccd
noncomputable def c842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c842tll c842tlr
noncomputable def c842trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e03383f2cfcb00eccc80f200cb0320ccb0f2
noncomputable def c842trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0ccc0f30f3b3ce00cc3f3
noncomputable def c842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c842trl c842trr
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tll_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tll.values = true := by
  decide +kernel
theorem c842tlr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tlr.values = true := by
  decide +kernel
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c842tll c842tlr (by decide +kernel) c842tll_closed c842tlr_closed
theorem c842trl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trl.values = true := by
  decide +kernel
theorem c842trr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trr.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c842trl c842trr (by decide +kernel) c842trl_closed c842trr_closed
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 11471388817
noncomputable def c843tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0d003c403f10c0340cf0000c000f00c3c03cf0
noncomputable def c843tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8cc3203cc8c0320f33403cd000c80c32
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c843tll c843tlr
noncomputable def c843trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3c30cf0f33303cc0cce33038cf0e0033b0033
noncomputable def c843trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0c0f03c3c3ff30cfcf0ff333fcc000f
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c843t⟩
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tll.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tlr.values = true := by
  decide +kernel
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trl.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trr.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 11599388817
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0c80ce000cc0d00c0cf003c43cd
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 11919388817
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0c80ce000cc0d00c0cf003c43cd
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 12047388817
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0000f0003300380032300c800ce0c33403f10c03430f0000c000f0003c403cd
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 12239388817
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00fc0c800e0338c0d0334cf000c0c3003c43cd
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 12559388817
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc00f033b0ce00cffcdc0cb3cdf3343cd3f3700e
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 14159388817
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0c800e0338c0d0334cf000c0c3003c43cd
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 14223388817
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0337c3103c70f1f3c003100c0c3033c0c31
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec338003ff370320f373cd3f3400e
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 14287388817
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f033800ec03b0ce00c8fcdff343cd3337ccdcf37032
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 14351388817
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0c800e0338c0d0334cf000c0c3003c43cd
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 14479388817
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0c800e0338c0d0334cf000c0c3003c43cd
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 14543388817
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13034c31f0c40f1f3c003100c0c3033c3031
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc00e033b0ce3f37fcdc3343cdcf37032
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 14607388817
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f033800ec03b0ce00c8fcdff343cd3337ccdcf37032
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14671388817
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0c800e0338c0d0334cf000c0c3003c43cd
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 14799388817
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03fc0c800e0338c0d0334cf000c0c3003c43cd
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 14863388817
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c4c0df3c0c3100c0c3033c3c31
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec338033ff370320f373cd3f3400e
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 14991388817
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d03370cdf3c00f100c0c3033c30f1
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03330cfc3300380ce3f37fcdc0cb0ce
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 15119388817
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0ce003b00ec338fcdff343cd3337ccdcf37032
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 15183388817
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03fc0c800e0338c0d0334cf000c0c3003c43cd
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 15247388817
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4c3f0f0fc000f1cc3c003f0000c030300c3c303f0
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd3ffc7fff10c0343ff1c3fc4cff1f3fc73ff1
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032ccf34f3cdfcf37c3cd00f3703cd30f3433cd
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003ff03380033000ff00cec03c8000e00338c0ce
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 15311388817
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00fcc0ff3000cc000e0033800f300f34300d0033430f0000c03030003c4c032
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 15375388817
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0cec33bfcdcf34fcdc0c8c0d03c70f130c403033c3cf0f0c43cd
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 16655388837
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00fc3cdc0c8c3203300f100c0cf00030c0d
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 16655388897
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03230c80ce03c4c0d00c0cf003303cd
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 16655388957
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf13cc7f3103c70cc0cc7cf000c0cf00333331
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce00ff03230c80cecf34fcd3037c0d0f37fcd
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 16655389057
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03230c80ce03c4c0d00c0cf003f03cd
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 16655389097
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0f37cfc03c70f103f30fc00c0cf0f3c0cfc
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff0ce00fcc3f30cbc323f37fcdc0c80ce
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 16655389137
noncomputable def c870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fc30fc3c3f0003f003f0000c030f0cc3c303f0
noncomputable def c870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c870tll c870tlr
noncomputable def c870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3433cdccf34c3cd0c03403cdc0f37c3cd
noncomputable def c870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ffc0ce000ff00ce300c8303200338c0ce
noncomputable def c870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c870trl c870trr
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c870t⟩
theorem c870tll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tll.values = true := by
  decide +kernel
theorem c870tlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlr.values = true := by
  decide +kernel
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c870tll c870tlr (by decide +kernel) c870tll_closed c870tlr_closed
theorem c870trl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trl.values = true := by
  decide +kernel
theorem c870trr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trr.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c870trl c870trr (by decide +kernel) c870trl_closed c870trr_closed
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 17999388817
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c7cf000c303033c00f1
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce300ffcd0f373cd3f37032
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 18447388817
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d3334ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300ff0cec0380ce000c032c0c8fcd0f373cdff3400e
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 18639388817
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c4c0d0334cf000c0c30f0c00f1
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033803330cc00e0f373cdc0cb00e
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 19087388817
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0c80ce30ccc0d00c0cf003c43cd
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 20559388817
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff00e033b0ce3f37fcdf3343cdcf37032
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 21007388817
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0380cec33bfcd00cb3cdf3343cd3f37032
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 21071388817
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3000c300300338c0323003b00030c33403f10c03430f0000c000f0003c403cd
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 21199388817
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0ce003b00ec338fcdff343cd3337ccdcf37032
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 21391388817
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d3334ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc03fc33803330cf032c038fcd0f373cdff340ce
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 21647388817
noncomputable def c880tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c880tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337ff130373f103c70f10fc4ff1
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c880tll c880tlr
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff3cec3383ce00cf00e03cb0f2ff343cdcf34fcdc0c80ce
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tll.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tlr.values = true := by
  decide +kernel
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 21775388817
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0320338c0d00c0cf003c43cd
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 23055388817
noncomputable def c882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc43ff0003c433f0000c030f000fc00ff0
noncomputable def c882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc800f2303c83fcd00f3433cd03f34c032
noncomputable def c882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c882tll c882tlr
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fff03ff03fff00ffc00fc00ff00ffccfce30f380fce303380ff233fc800ce00f38003f
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c882t⟩
theorem c882tll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tll.values = true := by
  decide +kernel
theorem c882tlr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlr.values = true := by
  decide +kernel
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c882tll c882tlr (by decide +kernel) c882tll_closed c882tlr_closed
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 24719388817
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8f0d0f370323fc00f100c033033c0c0d
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c3cfc80ce0f383c3
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 24847388817
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c803320c3343ccd00f3400f100fc40cf0000c030f00f3c0300d
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00cff00c30330f0cc30333b000330038c30e0033800c3
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 25359388817
noncomputable def c885tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c885tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334c0d3334ff1c3c43f1cfc7ff1
noncomputable def c885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c885tll c885tlr
noncomputable def c885trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33b032cf34fcdff3700e
noncomputable def c885trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3f300cc0f3c3cf3f3
noncomputable def c885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c885trl c885trr
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c885t⟩
theorem c885tll_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tll.values = true := by
  decide +kernel
theorem c885tlr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tlr.values = true := by
  decide +kernel
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c885tll c885tlr (by decide +kernel) c885tll_closed c885tlr_closed
theorem c885trl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885trl.values = true := by
  decide +kernel
theorem c885trr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885trr.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c885trl c885trr (by decide +kernel) c885trl_closed c885trr_closed
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 1308188897
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd3c343f13034ccd03303f03fc00f000c033033c00f1
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0f380cec33b3cec03b0f2cfcb33230c83323ccb30e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 14108188897
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc83cd3f340cd3034f0d33340f13fc00cc03c003030c0f3033c03f1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff3ce00ff0cecc380ce0f3b00ecfc800e3cc8c320ccb332c3c830e
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 92188997
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff00330cf000c00f00fc00f1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0c0f0cecc380ce0f3b0f2cfcb33230c83323ccb00e
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 156188997
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340cc03c4cf000c00f03fc03f1
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38303033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 220188997
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f370323334c0d3c343cd03c4ff00330cf000c00f00fc03f1
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38303c33b30e03383cecfcb0f20fc8f320ccb33203cb00e
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 412188997
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340cc03c4cf000c00f03fc03f1
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38303033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 540188997
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd00c8ccd3034f0d0f340cc03c4cf000c00f03fc03f1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0c0f0cecc380ce0f3b0f2cfcb33230c83323ccb00e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 604188997
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340cc03c4cf000c00f03fc03f1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0c3ce033b0cecf3b3f2c038f320ccb332c3cb30e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 732188997
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340cc03c4cf000c00f03fc03f1
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38333033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 796188997
noncomputable def c895tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f10f3c40ccc3ffc000cc003c43cf03f3c0f0f0000c030f0033c0f3f0
noncomputable def c895tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff34c0320f33403cd0cf34f30d3fc343c0d0c034f00d3f03430cd
noncomputable def c895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c895tll c895tlr
noncomputable def c895trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f2f33cbcf320ccc8cf320fcc8033230ccbcc320c0c8cc320f0cbc332
noncomputable def c895trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f38033303338ccce30f38cf0e00338cc0ef3fc8c00e30c38c0ce
noncomputable def c895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c895trl c895trr
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c895t⟩
theorem c895tll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tll.values = true := by
  decide +kernel
theorem c895tlr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlr.values = true := by
  decide +kernel
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c895tll c895tlr (by decide +kernel) c895tll_closed c895tlr_closed
theorem c895trl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trl.values = true := by
  decide +kernel
theorem c895trr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trr.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c895trl c895trr (by decide +kernel) c895trl_closed c895trr_closed
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 860188997
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f370323334c0d3c343cd03c40cc0f30cf000c00f03fc03f1
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38333c33b30e03383ce3fc8cf2cfc8f320ccb332c3cb00e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 1052188997
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340cc03c4cf000c00f03fc03f1
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38333033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 1116188997
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340cc03c4cf000c00f03fc03f1
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38333033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 1180188997
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f370323334c0d3c343cd03c4ff00330cf000c00f00fc03f1
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0ccf0cecc380ce0f3b0f2cfc8f320ccb33203cb00e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 1244188997
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c320f34f0d3334fcd0fc40cc03c4cf000c00f03fc0c0d
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcf3cec3383ce0ccf00ecc3b0f2ccc8f32cfc80ce
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 1308189097
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003f3cf0cfc0ff003c30f000c3030ccc0cf0
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc37ff13037c0df3c43f1f3f00f133c4ff1
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c901tll c901tlr
noncomputable def c901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb332ff37032f3343cd3f34c32
noncomputable def c901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f3ce303fc0f033b0cecfcb00ecc383ce
noncomputable def c901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c901trl c901trr
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901trl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901trl.values = true := by
  decide +kernel
theorem c901trr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901trr.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c901trl c901trr (by decide +kernel) c901trl_closed c901trr_closed
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 14108189097
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3c34ccd0fc40fc03c4c0d3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fcf38c3fc33b30e03383cecfc8f32c3c8332c0c8c32cccb00e
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 92189197
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d33340fc0ff0cf000c00f03fc00f1
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0f0f0cecc380ce0f3b0f2cfcb33230c83323ccb00e
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 156189197
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30323f340323334f0d03343cd0fc40fc03c4cf000c00f03fc0c0d
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383c3c33b30e03383cec03b3f20038f320ccb332c3c830e
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 220189197
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340fc03c4cf000c00f03fc03f1
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383c3033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 412189197
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff003f00f000c033033c00f1
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0f0f0cecc380ce0f3b0f2cfcb33230c83323ccb00e
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 540189197
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340fc03c4cf000c00f03fc03f1
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383c3033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 604189197
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c320f34f0d3334fcd0fc40fc03c4cf000c00f03fc0c0d
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f0f3cec3383ce000f00ecc3b0f2ccc8f32cfc80ce
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 796189197
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340fc03c4cf000c00f03fc03f1
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383f3033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 860189197
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200cb0320f34f0d3334fcd0fc40fc03c4cf000c00f03fc0c0d
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30f3b0ce333b3cecc3b00e0c3b0f2ccc8f32cfc80ce
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 1052189197
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff003f0cf000c00f00fc00f1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf0cecc380ce0f3b0f2cfcb33230c83323ccb00e
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 1116189197
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340fc03c4cf000c00f03fc03f1
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383f3033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 1180189197
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f370323334c0d3c343cd03c4ff003f0cf000c00f00fc03f1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcf0cecc380ce0f383f2cfc8f320ccb332c3cb00e
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 1244189197
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340fc03c4cf000c00f03fc03f1
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383f3033b0ce0f3b3f2c038f320ccb332c3cb30e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 1567388817
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c330343cd00c0cf003c7032
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 10527388817
noncomputable def c916tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cf000c00f0c3c3cf0
noncomputable def c916tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ccd3fc7ff13037ccd
noncomputable def c916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c916tll c916tlr
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30cf030c0f303fc0cc03000f0030338032c0cb00ec33bc03
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tll_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tll.values = true := by
  decide +kernel
theorem c916tlr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tlr.values = true := by
  decide +kernel
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c916tll c916tlr (by decide +kernel) c916tll_closed c916tlr_closed
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 14367388817
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c03f000c00e03383030f34c0d0334cf000c0c3003c7032
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 23327388817
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7ff003c70f10fc33f000c0cf0f3c0ff0
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8fcdff37032f3343cdffc4c0d33373cd
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3ce000f003033b0ce0fcb3f2c0383ce
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c300fc0ff030f0c3cc0cf03fc0c3c3
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 415388817
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38303cfcb332c3c80ce0f34c0d3c34ff000c0cf003c7032
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 543388817
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83cd3c34ccd3f340f10fc4cf000c00f03fc0c0d
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0c0030f3b3ce300f30e033800ec3cb3f2c03b0ce
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 607388817
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030f38003cfcb332c3c80ce0f34c0d3c34ff000c0cf003c7032
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 863388977
noncomputable def c922tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133303cc3f30ff000c00f033c00cc
noncomputable def c922tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c0c8c32f0c83cd3034f0d3334fcd
noncomputable def c922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c922tll c922tlr
noncomputable def c922trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ecfc8ff2ffc8cf23ccbf32c3cbcf2
noncomputable def c922trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccc3cecc380cec33b3ce
noncomputable def c922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c922trl c922trr
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922tll_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tll.values = true := by
  decide +kernel
theorem c922tlr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tlr.values = true := by
  decide +kernel
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c922tll c922tlr (by decide +kernel) c922tll_closed c922tlr_closed
theorem c922trl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922trl.values = true := by
  decide +kernel
theorem c922trr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922trr.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c922trl c922trr (by decide +kernel) c922trl_closed c922trr_closed
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 863388997
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3833333c8ff20338c0d0f343cc00c0cf003c7032
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 863389177
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd0fc4c0d0f343fc3ff03f000c0cf033f00f1
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccf3cec3383ce30cfff2c0383f233cbcf23fc80ce
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 2207388817
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37cf13037c0df3c00f100c303033c0cf1
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ff3333cfcf3c338333ff370320338f33
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 11167388817
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ec0c800eff343cd3f3403230340f10fc4cf000c00f0f3c0ccd
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cff3333cc00f0cccc33f0cf0cef0380ce00ccf33
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 15007388817
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff34ccdf3343cdf3c00f100c3c3033c0c0d
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0fcf33fccccf330cfc33c0380cec338333
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
