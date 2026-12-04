import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c675M : Machine 4 := unpackMachine4 542708487
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0c3c300313c03f000000c00f003cc0
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f0030c0f3033cc80f23cf403230c80ce
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 565108487
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c00c7fc00f00fc03033f003303c000000c003c03cc0
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3c303fb003cc0cc323cc833d00f4c3d3cf40f2
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 574708487
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3100f4c0c3f03fc03c33f003303c000000c003c03cc0
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3c00f303c30cf3203c8c320cf4f3d0cc80fe
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1857908487
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0310000c00303003d
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 3137908487
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0310000c00303003d
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 4417908487
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c403d0000c003030032
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 8257908487
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0310000c00303003d
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 9537908487
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0310000c00303003d
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 10817908487
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c403d0000c003030032
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 14657908487
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cb003300c0310000c00303003d
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 21057908487
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c40c00000c003c00cc0
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03c30cc030cf40f2c00f303
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 22337908487
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc0300c40f10000c00303003d
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 23617908487
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cb003300c0310000c00303003d
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 705908487
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c0cf0f2c0f40f233c8031c0c4c0c0000c00f03003d
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 789108487
noncomputable def c689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c3c03f00f3003000000c00f003300
noncomputable def c689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4c31f0c7f0c0c3330c3c30031
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c689tll c689tlr
noncomputable def c689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2fcf40f2c3cbc3d00f703d30f4f3d
noncomputable def c689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cfcce033b0ce333b033
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tll.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlr.values = true := by
  decide +kernel
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trl.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trr.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 792308487
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c3303cc03030f000000c00f003f00
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ccc4f31fcc4c31fc30031c0c4331
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23cf7f3d03c833dc0f4c3df0f733d
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033ccccccef3c80cec33bcce
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 795508487
noncomputable def c691tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c691tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf40320cf733d3cf703d30f4cf130c4f3100f7c3d
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c691tll c691tlr
noncomputable def c691trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3c8f32fcc833230cbc32ccc80f2
noncomputable def c691trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f3333bccec0cff0e033b30ef03830e3c3b0ce
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c691t⟩
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tll.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tlr.values = true := by
  decide +kernel
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691trl.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691trr.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 798708487
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c4003dcc0c430f13c3c4f00cfc030f0000000030000c0300031
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccfc0ce300cc00cecc0f400f23033bc033
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 821108487
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21e540003eec99d00000008a04003d6ec84c3c160000a04f058002795000f5add90000389f7640000efadd9000028000408000000004020b28000100000e00220f0003beec84c
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e0fadd6cc07856b75b301e0000168c0783eb5bae01e15ad6eb807809f75b301e0013eeb8000010f3820001764ce08f05beb5add3c16013eb74f0589f5add3c175ad6b7407809f5bae
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91146653) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad6efadc4fbd6b57d6a27d4027d6ec7dd800200010000), (unpackWindows 4 3 5 0x1e0782c0038000), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91146653) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 853108487
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3033f00f30000c0c033000000c00f000f00
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c31f0c403dfc300310c3330c3c33031
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c694tll c694tlr
noncomputable def c694trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0f233cbcf230c8f32f0f4f3dfcf40f2
noncomputable def c694trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333cccc0f3f338033033b0ce333b033
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694trl.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694trr.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 856308487
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33cc03033c0c3c03f000000c00f000cc0
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc403dc0f733100c70310cc4f31
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23cc80f2c3cbf3d0cf733d3cf4c32
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f33b033cccf0ce3038f0e0338cce
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 859508487
noncomputable def c696tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c696tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c696tll c696tlr
noncomputable def c696trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800efcc80f20ccb3323ccb0f2
noncomputable def c696trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c696trl c696trr
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696tll_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tll.values = true := by
  decide +kernel
theorem c696tlr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tlr.values = true := by
  decide +kernel
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c696tll c696tlr (by decide +kernel) c696tll_closed c696tlr_closed
theorem c696trl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696trl.values = true := by
  decide +kernel
theorem c696trr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696trr.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c696trl c696trr (by decide +kernel) c696trl_closed c696trr_closed
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 862708487
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c800f2000f4303dcc0f4f00cfc030f0000000030000c0300031
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccfc0ce300cc00ce3c3cbf0f23033bc033
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 1025908487
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f303c803d0cf70333c30fc03030f000000c003300031
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 2497908487
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3c0f2c0cccf303300310000c00303003d
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 3777908487
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f203f403dc0f70fd00c4cccf330c0c0000c00f033031
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cff3cf00fcf3fff2c0cf3f2f3c83f23fc8cf3
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 8897908487
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333cc03d3c300313c00000300030030300f2
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 10177908487
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c4cc00000c003c00fc0
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3330cf40f2c0cf0f3
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 11457908487
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3030f0c00c4cc00000c003c00fc0
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3330cc80f2c0cf0f3
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 15297908487
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03c8031c0c403df030ccc0000c003033ccc
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff33cfcf333cbcf2c0cf03f
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 21697908487
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c3003133003c00000c003c00fc0
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33cf3f33fcf3330cf40f2c0cf0f3
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 174708567
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c403dc0f7c0c0000c003030031
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300f03e33cbcf200f8c3e
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 238708567
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300c03ec3c8cf2f3cb03e
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 15381108587
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cfc03cc030303000000c00f000f00
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20338c3d30c4f3100f4f3d
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 15413108587
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc03033cc00f00fc03c03f000000c00f000cc0
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe00fc33d3cf40f23cc403d00c4c310cc4c3d
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 16661108587
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cfc03cc030303000000c00f000f00
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20338c3200f4c3d3cf4f32
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 16693108587
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc03033cc00f00fc03c03f000000c00f000cc0
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe00fcc323cc80f230f433d00c433100f4f3d
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 18049908587
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c403dc0f7c0c0000c003030031
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc0333cbcf2300c03f
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 18113908587
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0c403dc0f7c0c0000c003030031
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fcc03c3c8cf2f3cbc03
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 94708627
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0300cc0f300f000000c00f003f00
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf40f20338c3d00c433100f433d
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 158708627
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0c03d30f40f230f00310000c00f0000f1
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 222708627
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3d03c80ce30f00310000c00f00003d
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 414708627
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30303c80ce30f403100f4f3d30f3f00f303c000000c003c00f3c
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 478708627
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30303c80ce30f403100f4f3d30f3f00f303c000000c003c00f3c
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 542708627
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00031
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 606708627
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0ce000cf3d00f4c3d03c8f3cf300c3c3c000003003c00fc00031
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 734708627
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f2033833d00c403d30f4f3d
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1054708627
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0300cc0f300f000000c00f003f00
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cf40f20338c3d00c433100f433d
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1118708627
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0f20338c3d03c403d3cf4f3cf300c3c3c000003003c00fc00031
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1182708627
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303c80ce30f403100f4f3d30f3f00f303c000000c003c00f3c
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1246708627
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc0f200f4c3d3cf40ce
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 126708627
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c03d30f40f230f00fc0000c00f000031
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 254708627
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3d03c80fe30f00310000c00f00003d
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 446708627
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03f00f3003000000c00f000f00
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8c3d3cf003100f4f3d
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 510708627
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf40f203f8c3d00c433100f433d
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 574708627
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cc80f203f833d00c403d30f4f3d
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 638708627
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0c0f200f4c3d3cf40fe
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 830708627
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcc0f233f4ffd03f803100f7c000000c0030f0c3d
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 1086708627
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f00fc03c03f000000c00f000cc0
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3d03c80fe00f4c3d3cf00310cc433d
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 1278708627
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3d03c80fe30f00310000c00f00003d
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1310708647
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf3589e89bc000e00226f000389e89bc3cd6000a6f17383d0fb300028f43ecc173580029bc0028013ecc0f38004fb305ce0013ecc1735800010000000000400f358000100000a0001020f383d0fb30
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e60001684079804f5a19ae6000162573cbd0f45800000008a0400000087950032f43d160f3c804f4585cf2013d161735a1e89bc000e87a26f0f35a1e89bc0032013d160f3cbd0f458
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594919651772) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x79a1e87e59ae627a1f9400021e87e5000027a1f9400009f6cd1000087db34407989e87e501e687db30407989f6cc19ae627db30407980027ad01e6f43d6866b9bd0f5a19ae60009eb66b9a1f6cc1
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e687b20be6b9a1ec82f01e627b20bc00009eca1f000087b287e6b989ec82f3cd6f43d939735804f64e000ef43d938003804f64e0000043ce080003d0f3823cd6013d939735bd0f64e
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661170448357) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661135218081) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf43c027a1e813d000200010000), (unpackWindows 6 3 5 0x26b980f35cd679ac0038000), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594919651772) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661170448357) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661135218081) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 2590708647
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338030f000f4f03d003c800313c0c7f0000000030000c0f000f1
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 3870708647
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce00c3c003d3c0f400f20c0f00031000003000fc000f031
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 7710708647
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3f300fc303fcc0030003c00000003000fc003fc00
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00c3cf33d003c830ce000f4f03d3c0c4fc313ccc4fc3d
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 8990708647
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f00031fc303fcc00c0f3fc000cc03f0000000030000f003f300
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f3ccf400f20c338f03d030f4f331030c4fc31000f4fc3d
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 10270708647
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f00031fc303fcc00c0f3fc000cc03f0000000030000f003f300
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f030c800f20c3380c3d3f0f4003d3f0c4f3313c0f4f33d
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 14110708647
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b9b66cc0f3580029bc3ce39b66cc1738bed9b30002afb66cc1738e6d9b30002a013ecc0f38804fb305ce2013ecc1735800010000000000400f358000100000a0001020f38bed9b30
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9ae60009eb407989f6cc501e600016866b9800058900000021e5407980027ad5cd76cda790003db369e43cd76cda790f3589f69e4000e00226f000389f69e45cd627da7900000002281
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909272508) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19b64e08003804f64e0000043ce08079e6d95d99ae79b657640003ed938201e6fb65764079804f5d99ae6013d76400009f6cd501e76cdb3166b9db36cc500016cdb3566b9bed95d9
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79db2c8af9ae76cb22bc07989ec8af000027b2a7c0005b2ca9f9ae627b22bc003e6d964e3cd79b65938f35bed964e5cd6013d938003bed964e5cd6fb65939735e6d964e
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045153773134) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661145341125) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdb2fb66d9b09f6009e00200010000), (unpackWindows 6 3 5 0x26b980f35cd679ac0038000), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909272508) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045153773134) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661145341125) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 15390708647
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f13c3c400313c0c7f0310c0f0f03c000003000fc003f03c
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333f003c830ce000f4f03dfc0f4f0ce
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 16670708647
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d3c0f400313c0c7f0310c0f0f03c000003000fc003f03c
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333ffc3c830ce003c830f23c3c8f0ce
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 20510708647
noncomputable def c744tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x335c8002ac4000a0001020002c5d7408000bd75d02000045d710000000000400f558000100cd56000040000075d7100
noncomputable def c744tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d5628bb77335cf5d36d45ef3d74db517bcc5d36d4000e0022b10003bae8ac4cd73174db50003f5d36d4
noncomputable def c744tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1631148059332) c744tlll c744tllr
noncomputable def c744tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b9a80005895ef2eebabd000000022810000eb88a057bc8a2eaf43d57174dbb0f55f5d36eccd7228babd335cbbaeaf4
noncomputable def c744tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xde6a000a2b407a80028adae6a000a2b407ac5d75a1000000222540003ae889501ea000168407af5d75a1
noncomputable def c744tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821044499849) c744tlrl c744tlrr
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053805964764) c744tll c744tlr
noncomputable def c744trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab68a2eecdae6bd7772e779af5ddcb9aaf7d7772e779ac5ddcb9de6a01472e6abd8051cb9ae6b17772e6abdc5ddcb9
noncomputable def c744trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d571775cd8000011138200017444e0ab96bbaeecdde5a28bbb34076bbaeecdaadaeebbb37796bbaeecd
noncomputable def c744trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2995347713741) c744trll c744trlr
noncomputable def c744trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ef20145d580038051756cd720145d5b35cf5dd7365ef31775cd8003f5dd7363d57d775cd97bcf5dd736
noncomputable def c744trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaf6eeba79eb9abbae9e7de6aeeba79f79a8a2e9e70000eebae7c07abbae9afae6a28ba79eabd8a2e9e7
noncomputable def c744trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10677151) c744trrl c744trrr
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3529596852022) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996411112633) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1d7762eef5d78bae0145dd70a2e75d000200010000), (unpackWindows 9 3 5 0x557b5ef39ae779ad73501ea7aac0038000), c744t⟩
theorem c744tlll_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tlll.values = true := by
  decide +kernel
theorem c744tllr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tllr.values = true := by
  decide +kernel
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1631148059332) c744tlll c744tllr (by decide +kernel) c744tlll_closed c744tllr_closed
theorem c744tlrl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tlrl.values = true := by
  decide +kernel
theorem c744tlrr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tlrr.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821044499849) c744tlrl c744tlrr (by decide +kernel) c744tlrl_closed c744tlrr_closed
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053805964764) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trll_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trll.values = true := by
  decide +kernel
theorem c744trlr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trlr.values = true := by
  decide +kernel
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2995347713741) c744trll c744trlr (by decide +kernel) c744trll_closed c744trlr_closed
theorem c744trrl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trrl.values = true := by
  decide +kernel
theorem c744trrr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trrr.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10677151) c744trrl c744trrr (by decide +kernel) c744trrl_closed c744trrr_closed
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3529596852022) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996411112633) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 23070708647
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6ec8b331000380089bc3e6e27b3312f9b89eccc4000a0001020f9b80029bc00000000400f358000100bcd60000402f9b80029bc
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2013eec407980027adcde60009eb407c804fbb1cde600016240000008795000e27b3350003b22ccd400000008a0407980005a1
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271609732292) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef645998003804f64e3e6e013d93af9b804f64e0000043ce080003d95382cdf2f646ec407cc591bb1cdf31646ec40004595382
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2c8b237c07c89ec8dfcdf227b237c07cb22c8dfbe6f164599800009eca9fbe6ef645998003c5916663e6f1645998000322ca9f
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072598423142) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33484774321) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b22f644027b22c13d800200010000), (unpackWindows 8 3 5 0xcdf203e6f9b9f37cde603cc0038000), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271609732292) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072598423142) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33484774321) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 2622708647
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f803cf003c8f03d003f403f23c0c430fc000c7f0000000030000c0f0003d
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 7742708647
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f00031ffc03f3c00c0f3fc0003c03f0000000030000f0003f00
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f803cf3fcf400f20c3f8f03d030f4ff31030c4fc31000f4fc3d
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 10302708647
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3fbf8055db4000e00226f3fbfd5b0db43cd756c36d17bfd5b0db45efe01576d0f35c1b0db45eff06c36d0002800040800000000400f3580001003cd6013f6d3fbfc1b0db4
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x37fdb60dfc19af62ab7f066bd8002abd01e6000168407980027ad9af6d837f0400000087950000f6f2e74003b60de60000f06f277000389ede6000000008a0400041bcb9d
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1004259804) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17bfc1b06eefeff06c1bb8003d5b06ce000e013db38003c1b06ce3cd706c1bb800037973820000f6e0e08079b60d5f1dff6000ab5407989ed5f10000043ce0800041b8382
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26bd8aad87fdff62ab61fe6bdb60d87f01e6d8360bc0798aad82fdff6d8361fffbf80556ee000027b707cf3580556ee5eff56c1bbbfbfd5b06ee5efe0155bb8000360dc1f
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045243299566) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3847630806977) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8378f6f002ad5b08360013c556b60d13da00200010000), (unpackWindows 8 3 5 0xfefebdff7fdcd7b01e679ac0038000), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1004259804) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045243299566) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3847630806977) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 14142708647
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803ff000f4f03d003c830fc000c7f0000000030000c0f0f031
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 16702708647
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe00ffc003d3c0f400f20c0f00031000003000fc000f031
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 20542708647
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe0022b10002c5f7408000bd7dd02000075f710000000000400f558000100000117dc4000028000408
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea000168400000088950000fba22540000002281000f97cdb50f558a2fddc3d56febf7700003ee2281
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005488836) c751tll c751tlr
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ebdcbe6bc0003fafb9f01eb1cbe6bcf55bfb97ee000e0145f58f558a397ee000028bee7c0005d1138201dbdcbfb340000111382aaf797f72f407af5f75a101ea000a2b6abd8051cbd01db1cbfb34003e5fd7b6
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32956708257) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x32febfb91473d7de2fb80517f5fdcbe3978a2f7dd000200010000), (unpackWindows 4 3 5 0x1ea7aac0038000), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005488836) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32956708257) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 21822708647
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf400313c0c40ff10c0f033fc000003000fc0003ffc
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cff83ffe00ffc00f23c3f4f3fd3fff430fe
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 23102708647
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f400313c0c4003d0c0f033fc000003000fc0003ffc
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cff83ffe00ffc0ff23cff4fffd003c830fe
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 20494708667
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d00c43313cf0c3cf0f3f3c3303f000303c000000c003c03cc0
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33ff3380ce333803f03cbc32fcc8f3df0f433dfcf7cf2
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 1310708667
noncomputable def c755tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1a4d0fb303c68f43ecc171a3d0fb300029343ecc0002800040800000000400f1580001005c56000040000a3d0fb30
noncomputable def c755tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe29a22f0f15a1e88bc5c5687a22f000380088bc0028014ecc0f1a0053b305c68014ecc0003a1e88bc
noncomputable def c755tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1587608091440) c755tlll c755tllr
noncomputable def c755tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c73343d16171cbd0f4580033343d16000cbd0f4585c5629a22f0f1580028cc5c56000a330f1cbd0f458
noncomputable def c755tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x87db34407880029ad8ae2000a6b400000022810032014d160f1c80534585c72014d1600000008795
noncomputable def c755tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1588279178328) c755tlrl c755tlrr
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036574427324) c755tll c755tlr
noncomputable def c755trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x788a687e501e287a1f962b8a1e87e5000029a1f962b88a76cd18ae287db3440000a76cd101e229db34400021e87e5
noncomputable def c755trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e3343d688078bd0f5a28ae2f43d68a2b8800058a0000043ce080003d0f3820001343ce0807880005a2
noncomputable def c755trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385999464421) c755trll c755trlr
noncomputable def c755trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c57343d918003cd0f6463c57343d918f15bd0f64601e2014d68a2b880535a2000ef43d919715bd0f646
noncomputable def c755trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ae229b28be2b8a1eca2f01e229b28bc0000a6ca1f3c56014d9197158053646000087b287c078a1eca2f
noncomputable def c755trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939865670) c755trrl c755trrr
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386069353890) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32382086353) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa7343de878a6843d000200010000), (unpackWindows 6 3 5 0x22b880f15c5678ac0038000), c755t⟩
theorem c755tlll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlll.values = true := by
  decide +kernel
theorem c755tllr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tllr.values = true := by
  decide +kernel
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1587608091440) c755tlll c755tllr (by decide +kernel) c755tlll_closed c755tllr_closed
theorem c755tlrl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlrl.values = true := by
  decide +kernel
theorem c755tlrr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlrr.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1588279178328) c755tlrl c755tlrr (by decide +kernel) c755tlrl_closed c755tlrr_closed
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036574427324) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trll.values = true := by
  decide +kernel
theorem c755trlr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trlr.values = true := by
  decide +kernel
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385999464421) c755trll c755trlr (by decide +kernel) c755trll_closed c755trlr_closed
theorem c755trrl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trrl.values = true := by
  decide +kernel
theorem c755trrr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trrr.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939865670) c755trrl c755trrr (by decide +kernel) c755trrl_closed c755trrr_closed
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386069353890) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32382086353) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 2590708667
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338030f3c0f4f032003c80031003c7f0000000030000c0f0003d
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3870708667
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce00c3cf03d3c0c800f20c0f00031000003000fc000003d
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 7710708667
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3f300fc303fcc0030003c00000003000fc003fc00
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00c3cf332003c830ce3ccf4f032000f4f03d3f0f4fc32
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 8990708667
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f00031fc303fcc00c0f3fc000cc03f0000000030000f003f300
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f3ccc800f20c338f33d3c0c80c3d000f4f03d3f0f4fc32
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 10270708667
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f00031fc303fcc00c0f3fc000cc03f0000000030000f003f300
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f3ccc800f20c338f032030c8fc3d3c0f40c3d3ccf4fc32
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 14110708667
noncomputable def c761tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c6b9b66cc000380088bc002b9b66cc0f1aced9b305c6b3b66cc0f1ae6d9b305c6a014ecc000a8053b303c6a014ecc1715800010000000000400f158000100000a000102000aced9b30
noncomputable def c761tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e229db3562b88a76cd58ae2000a6b4000000879501e2000a6b40000a76cd55c576cda390003db368e43c576cda390f158a768e45c56000a3300038a768e45c5629da3900000002281
noncomputable def c761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036563523788) c761tll c761tlr
noncomputable def c761trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c573b65918003e6d9646000f3b65918f1580536465c56014d918f15ced964601e2000168800066d93828ae20001628000010f38201e36cdb3562b8db36cd500013b64e080038053646
noncomputable def c761trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78db2caaf8ae36cb2abc0788a6caaf000029b2a7c0005b2ca9f8ae229b2abe2b8ced95da01e39b6576a2b880535da5c579b6591807880535da01e33b6576a2b8e6d95da
noncomputable def c761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036671358534) c761trl c761trr
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95644885) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdb33b66d9b0a7600a600200010000), (unpackWindows 6 3 5 0x22b880f15c5678ac0038000), c761t⟩
theorem c761tll_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tll.values = true := by
  decide +kernel
theorem c761tlr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tlr.values = true := by
  decide +kernel
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036563523788) c761tll c761tlr (by decide +kernel) c761tll_closed c761tlr_closed
theorem c761trl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761trl.values = true := by
  decide +kernel
theorem c761trr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761trr.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036671358534) c761trl c761trr (by decide +kernel) c761trl_closed c761trr_closed
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95644885) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 15390708667
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1000f400310c3c4f0f10c0f0f03c000003000fc003f03c
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333f003c830cefc0f4f032fc0c8f0ce
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 16670708667
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d3c0c80031000f4f03d0c0f0f03c000003000fc003f03c
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333ffc3c830ce003c830f23c3c8f0ce
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 2) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 20510708667
noncomputable def c764tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c0fcc0000c00c3003c00000003000fc003fc00
noncomputable def c764tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf3fc3c0ccf3f03c0f303fcc00c0f03c3c
noncomputable def c764tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c764tlll c764tllr
noncomputable def c764tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3313f3f3fcfc000c40cfc0c3f0f0fcfc3f03cfc
noncomputable def c764tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8f33dfccf7fc3d3c0f7f03d3f0f4033d
noncomputable def c764tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c764tlrl c764tlrr
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c764tll c764tlr
noncomputable def c764trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf23c3cbf0f2033cbf3323f0cbfc323ccc800f2
noncomputable def c764trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3bfc0e0cc383c0e0c038f00efc038fc0e
noncomputable def c764trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c764trll c764trlr
noncomputable def c764trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03fff338003f0c0fc3cce0c338f0cefc338fcce
noncomputable def c764trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfffc3f030fc3c3f3f0fc033f
noncomputable def c764trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c764trrl c764trrr
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c764t⟩
theorem c764tlll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlll.values = true := by
  decide +kernel
theorem c764tllr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tllr.values = true := by
  decide +kernel
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c764tlll c764tllr (by decide +kernel) c764tlll_closed c764tllr_closed
theorem c764tlrl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlrl.values = true := by
  decide +kernel
theorem c764tlrr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlrr.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c764tlrl c764tlrr (by decide +kernel) c764tlrl_closed c764tlrr_closed
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trll.values = true := by
  decide +kernel
theorem c764trlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trlr.values = true := by
  decide +kernel
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c764trll c764trlr (by decide +kernel) c764trll_closed c764trlr_closed
theorem c764trrl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trrl.values = true := by
  decide +kernel
theorem c764trrr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trrr.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c764trrl c764trrr (by decide +kernel) c764trrl_closed c764trrr_closed
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 23070708667
noncomputable def c765tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6e29b3352f9b80028cc000e29b3350f9b8a6ccd4000a000102000380088bc00000000400f158000100bc560000400f9b80028cc
noncomputable def c765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcde20001628000010f38200013654e08000559538200000021e5407880029ad3e6ecab3352f9bb2accd400000008a0737880029ad
noncomputable def c765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 992660692) c765tll c765tlr
noncomputable def c765trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf365599800380536463e6e014d91af9b8053646cdf33656ec807cd595bb201f2014eecb37c8053bb201f33656ecb37cd595bb2
noncomputable def c765trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2cab2b7c07c8a6cadfcdf229b2b7c07cb2acadfbe6f56559980000a6ca9fbe6f3655998003d5956663e6f565599800032aca9f
noncomputable def c765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072615216742) c765trl c765trr
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473890) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab2b3654029b2ac14d800200010000), (unpackWindows 8 3 5 0xcdf203e6f9b9f37cde203c40038000), c765t⟩
theorem c765tll_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tll.values = true := by
  decide +kernel
theorem c765tlr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tlr.values = true := by
  decide +kernel
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 992660692) c765tll c765tlr (by decide +kernel) c765tll_closed c765tlr_closed
theorem c765trl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trl.values = true := by
  decide +kernel
theorem c765trr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trr.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072615216742) c765trl c765trr (by decide +kernel) c765trl_closed c765trr_closed
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473890) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
