import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def c258M : Machine 4 := unpackMachine4 758879227
noncomputable def c258tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b2b217972cb3ad95e5cb2ceb000872cacac0021cb2ceb217972c959c0001081d590000420000000004001590000408759c00010825590000420
noncomputable def c258tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d67010bb64959c042ed9000ae579944b3ab95e6512b2ae579944002a85e6512ceaa179944002a000a512cea8008944acaa0022512b2aa179944
noncomputable def c258tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2966586627884) c258tlll c258tllr
noncomputable def c258tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6579281000c000a2565592f2bb6400000008a040002179281959cbcaed901592f2bb647564042ed92559010bb64759cbcaed91d592f2bb64
noncomputable def c258tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ceb21795b9acac85e56e6b2665798adb3ac00216e6b2b00085b9b39885e62b6b2621798ad000d95e6256ce600088adac9800222b6ce665798ad
noncomputable def c258tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 840407189) c258tlrl c258tlrr
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 92611328868) c258tll c258tlr
noncomputable def c258trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b2ae5795c900000114c0ab2aa1795c9002b95e5726ceae5795c9acaa002172400aa1795c9acad95e56e400a80085c9b3aa0021726ceaa1795c9
noncomputable def c258trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1592f2bcd67564bcaf3580002f2bcd6759cbcaf35a5672f2bcd60564042f359d59010bcd60000042f359d67010bcd6959c042f35a559010bcd6
noncomputable def c258trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49435394) c258trll c258trlr
noncomputable def c258trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25592f2b65a00000146a6e5672f2b65a0564bcad969d592f2b65a7564042d96a559010b65a759c042d96a567010b65a0564042d969d672f2b65a
noncomputable def c258trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9564bcc6ace5672f31ab30564bcc6acdd592f31ab375640446ace5590111ab3759c0446ace5670111ab305640446acdd672f31ab3
noncomputable def c258trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49486491) c258trrl c258trrr
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566560857302) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086845711801) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x195e50bcaf2b021600200010000), (unpackWindows 11 3 5 0x1595aceb5655b3aa00565593ab205652b39d670000), c258t⟩
theorem c258tlll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlll.values = true := by
  decide +kernel
theorem c258tllr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tllr.values = true := by
  decide +kernel
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2966586627884) c258tlll c258tllr (by decide +kernel) c258tlll_closed c258tllr_closed
theorem c258tlrl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlrl.values = true := by
  decide +kernel
theorem c258tlrr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlrr.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 840407189) c258tlrl c258tlrr (by decide +kernel) c258tlrl_closed c258tlrr_closed
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 92611328868) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trll.values = true := by
  decide +kernel
theorem c258trlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trlr.values = true := by
  decide +kernel
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49435394) c258trll c258trlr (by decide +kernel) c258trll_closed c258trlr_closed
theorem c258trrl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trrl.values = true := by
  decide +kernel
theorem c258trrr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trrr.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49486491) c258trrl c258trrr (by decide +kernel) c258trrl_closed c258trrr_closed
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566560857302) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086845711801) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 704479287
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f7c0c0000c003030031
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033c308cc2f3080f3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 8384479427
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03080f30cf403d30f4f3d3cf3cc030f03000003c00fc00031
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 9664479427
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03080f30cf403d30f4f3d00c4c3c3cf3f000003c00f300331
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 21184479427
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c203cc33d0cc403d30f4f3d
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 22464479427
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43f1fff003100f4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3c203cfffd0ff4ffd03083f3
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 723679447
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c7c31fcc433c000030030f0f3c
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333383ce3f3833d3fc7ff100f40c2
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 726879447
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380f3030803d0cf4ccef3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 730079447
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc40310000c3c3cf3c31
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccce3f380c200f433d000830e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 8384479487
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d30f7f3c0cf0f3c00c7cc030f03000003c00fc03c3c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33cfcf3033fc33fccff3d0cf4f3d03080f3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 9664479487
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3dfcf00310cc4c3cf0f3f000003c00f300f3c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f3f3cc0cf030bc330cf4f3dfcf7f33
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 21184479487
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc4ffc33f3cfc0ff3ffc
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccff3df0f433d3cf40c2
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 22464479487
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f4c3df0f4cfd0fc4ffc00c4c3c0003c0033f003d
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc0f30fcc3c2fff40c2f0cfc3f
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 835679327
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0c230380ce00c4c310003000003003d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 835679427
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce03cc03d0308c0e00f003100030003000c31
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 835679527
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3100f033c00c40c00003000cc030c0
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0e03380c23cc403d0cf4c0e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 8547679207
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f3030833d3cf4c3e00f7cc000c43000003c00fc00c3d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 9827679207
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f3030833d3cf4c3e00f40310cc7f000003c00f300c3d
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 21347679207
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7fc000c7cc00003c00fc003c0
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03cc0c230f433d3cf4c3e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 2195679207
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f030803d0cf40ce30c70c000c43000003000cc00f31
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 2198879207
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f030803d0cf40ce0cc403130c73000003000c300f31
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2205279207
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc403df0c43313cc70c000c730000030000300c31
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3c33303cccce03080cef338cf3
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 2227679207
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c0c23cc403d0cf40fe
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 14976479327
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc3d03080f330300310003c00003003d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 14976479527
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03ccc3f3cfcf3d00f4c3d0cf40c2
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 21376479387
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433100f4ccc00000c00330031
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc0f333cfc3f
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 21376479427
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03ccc3f3cfcf3d00f4c3d0cf40c2
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part069
