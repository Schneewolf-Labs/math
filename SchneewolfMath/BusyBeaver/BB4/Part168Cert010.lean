import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c659M : Machine 4 := unpackMachine4 71677497
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330fc0ec0f4c023038c03
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 71677537
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff133ff0c3fc03ff0c031303f03ff0300f033f0000c030f003fc003fc
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc30ff0c30c30cf383fce0cf0ccffdcc008c3fd303f403fd03ff4300e
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 71677557
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fc0ec0f4c0230380c3
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 71677577
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc30c03830c30330b30020c3083cc2300f40331003c4033c000c0c03c300c4033d
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 71677597
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c703c00c003cc0c403d
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 135677217
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330cc0230380c3c3c403d00c303103c703d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 199677217
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3303800ec0380c3c0f70f100f703100c003103c4c02
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 1543677217
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0c330380c3330c03dc0f40f100c3031c3c4c02
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 7943677217
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfd003f4c0fd333c4c0f1033c4c03d300c43330cccc33030000c0303000cc000f1
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf3003c33c3ccf0c00cfcc30f330e0c30f300ecc008300e0cc3803c3
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 20743677217
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd00ff4c03d303f4c3fd003c43ff0300c433f0000c030f003fc00ff1
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff300fcc0ff30ffc33c303f0c3fce0c03833ce0c30c3fc3
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 391677237
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0c30cc03dcc008300e300c400f1000c000f000c3003f1
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 391677257
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f30020c03800f1000c0030c300c4c03d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 391677277
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x308c33dcc008c03d033c4ccf100cf400f100cc4c33130c30003000cc0030c300c4c0f1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc30330c3cc30c30c330eccc3b30c30c0383cc2cf3080cc20c30b30c2c330b300e
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 391677297
noncomputable def c672tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5419f6664ad5067e96c005419f66642d5067d999005419fa5b00000000060000019f6614000067e96c0b5419fa5b0
noncomputable def c672tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6afd2ea8405abf4baa12d6afd2ea8519800009990000000ca040003f4b28101500019e54002bf4baa1
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548578945) c672tll c672tlr
noncomputable def c672trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5a99fa42e000a000103800299fa42e016a67e90b8a8280003020150033f3a4b5400cfce9ad50033f3a73098000302
noncomputable def c672trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa18033f56c00600cfd5b2a18033f56ca8c80cfb432a32001a0faa8c800683e000a033ec8ea8c80cfb43
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979258147886) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209033320397) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33f4033c0030000), (unpackWindows 11 3 5 0x15464a8cd6b52d6a02d519856a82d5002a00028000), c672t⟩
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tll.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlr.values = true := by
  decide +kernel
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548578945) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trl.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trr.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979258147886) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209033320397) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 391677337
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3d30cc400f1300f4c031000c00c3000c30cc31
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c0383c0e0c30f30c2cc00b3c02ccc0b3cc2
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 391677377
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c4c30c000c0033000c300031
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008cc3d30cf4003d303c40cf1333c4c03d
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b3cc20c03b3302030083c02cf00b30c2
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f30c30f30c00c3cf038330eccc3830c3
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 391677397
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c4c03d330f4cc31000c0030c300c4c331
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30f0380c030c30f3cc2cf00b3302cc308300e
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 391677437
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccfc03ff0cffc330f0000c00f300c3c033f0
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4c3f133fc400f103cf0cf3c300c40cf1
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc338300e0fc38cffd00ff4c3fd03ff73002
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c3cff3830c3cc30f33c3
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 391677457
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7c031003c430f13ccf3f33c000c0033c0ccf0c031
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3fc03830c33c30c300e300f7c03dcc008f00e
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 391677477
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33dcc008c03d033c4ccf100cf4c031003c4033c000c0033030cf0c0f1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc30c30f30c30330f300e0cc3b3cc2cc3083cc20c03b330e
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 391677497
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f30020c03800f1000c0033c300c4c03d
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 391677537
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c3cc30c33b30020c0383cce300f400f100fc4033c000c00cf0300c4c33d
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 391677557
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x159800067cd2d6afb36aa6b5abecdaa9000afb36aa405400067955660000266405abecdaa90000000ca06b5519f66e401500000a0405519f66e40000000060000019f66942d5467d9b900003ecd281
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab2033ed0eaac80cfb43aab2001a0fab5a99f65362ab2001a0f800280cfb23016a67d94d8002800040e000a67d94d8a8280003022d54033f366b5500cfcd9cc260000c08b5a99f6536
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817864921) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33ec033c0030000), (unpackWindows 12 3 5 0xaab25566b5a96b5016aacc2b5516aa015402a00028000), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817864921) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 391677577
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d30cf4ccf1303c40cf1300f4c03100cc4033c000c0033030cf000f1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c3ccc3830c30330c300ecc0383cc20c3080cc2cf308330e
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 391677597
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c0f1033c4ccf130cf0c031000c0033000cf000f1
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30f330e0c03b300e0cc3830c3
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 455677217
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30c0cc30c3083cc20c038c03d00cf40331000c0c031003c73002
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 519677217
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c300e00c38c03d000c0c031003c73002
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1863677217
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3308c023c0833d00f703dccf43f103c70f1c0c40300cc00f0ccc73f1
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f330c0c3c30c00fcc0cc030c0c0033c38ccec00cf03
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 8263677217
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c4c03d330f4cc31000c00c30300c4c331
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f03830c30f30f3cc2cf00b3302cc308300e
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 14663677217
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc733103c70f133c0ff000c0c303cc3031
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330b3fd3008f0203f70fdc0f433dccf43fd
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f3033f380033038f0e333b003
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3c3c30ccc30f0cfc3
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 21063677217
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30c033f0f338300e0c33830c330cf403f1300f4c031000c00cf0003c73002
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 711677237
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c30303033031
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc0ec0f4c0230380f3
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 711677257
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc02303b0f300f40f1c3c7c0c00c0c0cc0c703d
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 711677337
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccc03dcc008300e3c030c031000c0000c0c03000f1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 711677377
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cf00e300800e303803d03c70f100c40303033c0cc0c703d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 711677537
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0c0313cff00ffc0fff0f0fc00ff0f03c000c00ff00c3f033fc
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff30cf383fce0c3cccffdcc008c0fd03fc4c03d30ff4300e
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 711677577
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cf0ce30380ce333b03dc3c403dc0c403030f3c3c03c4c02
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 839677217
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3303bc0ec3cc03dc0f40f100c3031c3c4c02
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 2183677217
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d33c7cf100f40f100c3030c0c70f1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303f0f3303bc0e03cccf3
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 1031677237
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccc03dcc008300e00f30c031000c0000c0033000f1
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 1031677257
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff40ff1300f400fd03f30c031000c00ff000f3000f1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc30f300fcc33f30c03833ce03ff4cffdcc0083fce
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1031677277
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd003f4003d300f4c0fd003c40fcc300c40ff0000c003f000f300ff1
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc3ff300fcc00f30c3cc33f303f3803ce0cf38300e33ff73002003383fce
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 1031677337
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c3cc03f30cfcccfcc00ff0000c00f300fcc003cc
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd33cf4c0fd033f4cff1033c4c3f103fc4c03d
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcecf33833ceccf383f0e33ff730020c03b30ce
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff30cfcf33f30ffcf3cf30c3cf30f30f3cc03f3
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1031677357
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd03fc4c03d03cf4c03103cc403cc000c003f003f3000f1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc3fce0c3cc0cf30ff08300e33ff730020cf0833ce
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1031677377
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc40c31330c40fcc000c003f000f30c031
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4c0fd333f4cc3d03fc4c03d030f4cf3d
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c703tll c703tlr
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc3cf30cfcc00f30cf383fce0c3cc300eccf0b3fc20fc0b3002cf0080f02cfc083c0e
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 1031677397
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf303ccc30f30c33b30020c0383cce300f400f100fc403cc000c00cf0300c4cf3d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 1031677477
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cc008300e0c33800f1000c003fc300c4c03d
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1031677537
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c40ff1300f40ffc000c00ff000ff0c031
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc30f30cfcc33ce33ff730020c0383fce
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 1031677557
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f40ff1300f4c031000c003fc03ff000f1
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc30f30cfcc33ce33ff730020c0383fce
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 1031677577
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd03fc4c03d03cf4c03103cc403fc000c003f003ff000f1
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff30ff3830f3033cc3fc20c03833c233ff7300203f0833ce
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 1031677597
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c40ff1300f40ffc000c00ff000ff0c031
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc33f303fcc33ce33ff730020c0383fce
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1095677217
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f403fd30ff40ff1000c0c031003c4c03d
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3fcecc008300e0cf3830f3
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 1159677217
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300203cf400fd033f400f1000c0c03103cc4c03d
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc30f3033cc300e0cf080fc20ff0803ce
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 8903677217
noncomputable def c712tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1003c40cf130fc73f30000c00f300fcc0c031
noncomputable def c712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038cffdcc008ccfd33cf4c0fd033f4c3fd
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c712tll c712tlr
noncomputable def c712trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc3cc3cf3cf3cf3fcecc33b3cceccf3830f3
noncomputable def c712trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3f3ff3ccfcc0ff30ffcc03cf
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c712t⟩
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tll.values = true := by
  decide +kernel
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlr.values = true := by
  decide +kernel
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trl.values = true := by
  decide +kernel
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trr.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 21703677217
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd300f4c0fd30ff400f1000c00ff0300c40ff1
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ff300ffc30f30c03833ce0ff3833f3
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 4231861217
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dc3c4cf1f3c4031c0c4c3000c3030f0c00f1
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc0e000f0030008c02c334ccdf334c0e
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 4231869217
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c4cf1f3c4031c0c4c3000c3030f0c00f1
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc0e000f003003b00ef3340023008c0e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 4231877217
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1f0c303100c303030c00f1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c003c00c00f3008c0e3337ccd000bc0e
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 4231893217
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f100cc03330000c03030cc0c33330
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0033003f300e0cc3b330ec000b3002303340ccd33334300e
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 4231901217
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30302c300b3c02c000800f100337300200cc4c031330c40c30000c030300f0c0c331
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc30f3003c030330c0ccc0f3000c300e0f03830c20030b00c2cc308cc03
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 4231909217
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c0200c0b3002003370002c3008cc3130cc43c30000c03030300c400f1
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303cc30f3300cc3033003c3c0e3000f30c2ccc0b00c20c0380c03
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 4231917217
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c02cf00b0002003c400cdcc008c031330c40c30000c030300f0c0c331
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303cc30f00c0cc3033003c3c0e3000f30c2ccc0b00c20c038cc03
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 4231949217
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f133c7cf1f0c303100c303030c00f1
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c003c00c00f3008c0e33f7cfd000bc0e
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 4231973217
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f4c031003c40ff10cfc00ff0000c0303000fc03ff0
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c33ce0ff38c003c000b300230ff40ffd33ff4300e
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 4231981217
noncomputable def c723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c3000c303030c3031
noncomputable def c723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f7ff10fc73f13fc703d
noncomputable def c723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c723tll c723tlr
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f003003ffcef338fce000fc0e3008c0efff43fdcff4ffd0008cce
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tll_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tll.values = true := by
  decide +kernel
theorem c723tlr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tlr.values = true := by
  decide +kernel
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c723tll c723tlr (by decide +kernel) c723tll_closed c723tlr_closed
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 4231989217
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c02cf00b0002003c400fdcc008c031330c40c30000c030300f0c0cf31
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0f33c3ccf033300c0f033003c300e0f03b03c2cfc0803c2ccf08c003
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 4295893217
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003c300f3000cf0020c038300330008000dc00083031000c0c031003c73002
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 4295973217
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd300f4c0fd03fc400f100fc4003d300c40ff00ffc030f0000c000f00cfc03031
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003c300f3000c33ce0ff3830030c03b30023c00b000203ff4cffd3000830ce
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 4551893217
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf10ccc33330000c3303000cc0c031
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c330eccc38c033cc008300e03334cccdc000b300e
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 4551973217
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc40ff0000c330300cfc03ff0
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0cf383fce300cf300203ff4cffdc0008300e
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 4871861217
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dffc400dcfc70f10fc4ff1c0c7cf000c70f000c00f033c00f1
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b033300bfcd000b3cdc3343cd3f34c0e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 4871869217
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b0330338c02303bfcdcf34fcd000b0ce
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 4871877217
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdffc700dcfc70f10fc4ff1c0c7cf000c70f000c00f033c00f1
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf003c033c0cf00f333800e30380023f37fcd300bcce
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 4871893217
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c43cf0cf3c030f00fcc33f30cc3c3333000cc033300f0c000300c0c33030cf0c00f30
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf340ccd3333400cd30c34cf0d30334c00d333c4c3f1303c4c33133cc400f1033c4cc0d
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03b33c20c03b3cc2cc30b0cc2c0f0b3f02ccc0b0f02cf00b0002cc00b0c02c0c0b00c2
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0f3303cc30f33ccccc3330cccc00fcf33b3f0ecc33b330ecf038330e0fc38c033
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 4871909217
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1330c4cf31003c43cf0000c000f00c3c0c031
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c020c00b300203008000233034cf0d00f370002
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ceccf08300e0f03b3f02cf0080f02c3c0b03c2
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f0003cc00f3303ccc33000ccc033030cccf33
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 4871949217
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0f73f1c3c43f13fc7cf0c0c70f000c00f033c00f1
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ff338033c0ccc02303bffdcff4ffd0008cce
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 4871973217
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff400f103fc4c0fd03fc03ff0000c030f00cfc0c031
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0cf383fce300cf300203ff4cffdc0008300e
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 4871981217
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7ff1c0f73f1f3c43f13fc70f1c0c40f133c003003c30f0f3c0cf1
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0cc00fff3bcce3f38033f038c02303bffdcff4ffd0008cce
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 4871989217
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc000b300230cf4cf3d00ff400f100fc40cf0000c030f0300c4c03d
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c030f300cc033303ccc300e0c3383cc20c3080cc203f083cce
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 4935845217
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccc0ef03b0330008cf1f3c40f100c3031c3c4c02
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 4999845217
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f00c3cc03303308300e00ccf30020030800f1000c0c031c000830c2
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 5063853217
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c03cf00338c0330c3cf0002cc00800f1000c0c03100034300e
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 5063893217
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c03cf00338c0330c3cf0002cc00800f1000c0c03100034300e
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 5063973217
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f403fd000f403f103fc4c03d300c40ff00ffc030f0000c000f00cfc000f1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f00f3cc0330cf383fce0c3cc300e0033b000203ff4cffdcc00830ce
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 5511845217
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fc0e3008c0e000f0f133c703100c303003c7cf1
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 5831893217
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1f03c700f1303c40cf1300c4c330f0cc00330000c03030c0cc000f1
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00fc00ccc00f3cc38330eccc3bf30e0c03b00cdcc00bfcf1cf3c4fcf100337300e
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 5831909217
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3b46d55e878ed1b550000000ca04a860003b4d7a18000ed354fa80768e001500000a0405a80768e0000000006010c9800018043ea01da3810f40000281
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1e828000302000a00010390a50ed17d952943b45f64a82800030200143b45f65e850ed17d9429e3b46d554a78ed1b5553d0000df640a50ed17d9
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44978477909) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x529568d94f80a780764467a1568d94f80a55a3653e429568d94f90f45a3653e53d168d94f90f40076c32000168d94580540076c3253d001db0c80055a3653e
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10a78ed8aa3529e3b62a8c0028ed8aa37a1e3b62a8c0a78ed8aa353d0001985ca86000099b529e01d9118054000661743d0001985de86000099b
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1144475051078) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2097957307406) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b440018000), (unpackWindows 16 3 5 0x529e853c0a7bd0f7a1854314a5214a0294f42800529e843d002a00028000), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44978477909) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1144475051078) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2097957307406) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 5831981217
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f100c0c30c0c4cf1
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce00cc00f303bc0e03f70fd3008cce
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 5831989217
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28f73de500183dce3b40004f73da50000000ca040004e33da52a9c000f754004ee719d8017201ee7c0004c67b998000000006014ea80001800013b9ee6600550000281
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a9c0002a6c0028f7ccab00013d9920c0004e3648301540019c5c0006e7b6160001b9c6cc80006e7b3022a8a0000c08000467b302000a0001438055007be3a
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693923565) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6e7b8cf601ee7b98f739c67b9c40018000), (unpackWindows 4 3 5 0x2a9c02a80028000), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693923565) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 6151853217
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003cccec034c02303bcce
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 6151869217
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b0330338c02303bfcdcf34fcd000b0ce
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 6151909217
noncomputable def c750tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310f3c0c3f033fc030f0000c000f0303c0ccf0
noncomputable def c750tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00343ff13003403f130cc4cf31003c433f1
noncomputable def c750tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c750tlll c750tllr
noncomputable def c750tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf37c0cdf3334cf0df3034c30df0c37cf0d
noncomputable def c750tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0b3c023f008f002f3f343002cc0083c02
noncomputable def c750tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c750tlrl c750tlrr
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c750tll c750tlr
noncomputable def c750trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0eccf0b3fc20c03b30c203c0b3f023fc0b3cc2
noncomputable def c750trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc0033c00ccf3ce3c3383cce3f338ffce
noncomputable def c750trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c750trll c750trlr
noncomputable def c750trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cccf33c03ccc333c30cccc33c0ccf0f33
noncomputable def c750trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3c3c0f30c3c300fc3fcc000f3003ccc0f
noncomputable def c750trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c750trrl c750trrr
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c750t⟩
theorem c750tlll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlll.values = true := by
  decide +kernel
theorem c750tllr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tllr.values = true := by
  decide +kernel
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c750tlll c750tllr (by decide +kernel) c750tlll_closed c750tllr_closed
theorem c750tlrl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlrl.values = true := by
  decide +kernel
theorem c750tlrr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlrr.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c750tlrl c750tlrr (by decide +kernel) c750tlrl_closed c750tlrr_closed
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trll.values = true := by
  decide +kernel
theorem c750trlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trlr.values = true := by
  decide +kernel
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c750trll c750trlr (by decide +kernel) c750trll_closed c750trlr_closed
theorem c750trrl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trrl.values = true := by
  decide +kernel
theorem c750trrr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trrr.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c750trrl c750trrr (by decide +kernel) c750trrl_closed c750trrr_closed
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
