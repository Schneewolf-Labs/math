import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c659M : Machine 4 := unpackMachine4 606705427
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303c80ce000c03230f433d3cf4332
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 734705427
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20338f3d00f4c3d0cf4032
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1054705427
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0cc0f300c3c3c03f000000c00f0000c0
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc33203c80ce0cf4f3d0c0403d30f4032
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1118705427
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307cc030f0f3c3c03f000000c00f000cc0
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccc00e0c380ce00c833230f433d3cf40f2
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1182705427
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20338f3d00f4c3d0cf4032
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1246705427
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cc03f03fc03c03f000000c00f000cc0
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0f203383333cf403200f4c3d0cf4332
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 126705427
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c330f403203c80fc0007c000000c0030f003d
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 254705427
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3d00c80f230f00010000c00f00003d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 446705427
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030f0cc0f300fc00c00f000000c00f003f00
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33203c80fe0cf4f3d000403d30f4032
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 574705427
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33203c80fe0cf4f3d000403d30f4032
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 638705427
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cc03f03fc03c03f000000c00f000cc0
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030f0c0f203f80033cf403200f4c3d0cf4332
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 830705427
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f303c8ffd00c80fe30f400100f7c000000c0030f0cfd
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 1150705427
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcc0f230f403203f80010f07c000000c0030f003d
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 1278705427
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fccc3d00c80f230f00010000c00f00003d
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1905447
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2c0cb03d00c80f2f004001c004c3c0000c00f0f003d
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 20494705467
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f430100f7f3cf0f0f3c0007cc00300cc03c000003003c00fc00c3c
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cffcce0338cce00fc0f20ccbf3200c833d3cf7f3df0cbcf2
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1310705467
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc338030f3c0c8f03d000c800f200c04303c00007f00000000300000300003d
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 3870705467
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338030f000c8f032003c80001000f7f0000000030000c0f0f03d
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 7710705467
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c00007fcc0fcc03f0c00c0f03c00ff003f000000003000030003300
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce00c3c00f23f0c8f3320c33800323c0c8fc3d3c0f40c3d3ccf40c32
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 10270705467
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1000f4303cfc303fcc00f0f3fc000cc03f0000000030000f003f300
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f3ccc800f20c338f032030c8f33d030f4fc3d000c8fc32
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 14110705467
noncomputable def c679tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4be77a5e8a0ef480027c400277a5e8a0ef9c697a284be71a5e8a0ef9de97a284be601468a00098051a283be601468a12f480001000000000040004480001006bd20000400009c697a28
noncomputable def c679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de28d2f35e978a34bcd035e000a29400200028a57a5e000a2940000a34bcd4bd34bd1f70003d2f47dc3bd34bd1f70ef48a347dc001a0009f100038a347dc4bd228d1f700000002201
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583060420) c679tll c679tlr
noncomputable def c679trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bd31a5d4f92f4c69753e001a01454f8ef4805153e4bd201454f8003c69753e035e0001228002000048a7a5e0001228000469738201df4bd2f35e97d2f4bcd00017a5ce080000051692
noncomputable def c679trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7a5f4baa69c0000a2a9b77a5e28aa69c00052ea99f01de28aa69c077d2ea9a701df7a5d348077c6974d27a5f1a5d34807780514d23bd37a5d4f92f4de9753e7a5e0145349e97de974d2
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038710078) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86985677) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17a5e34bd2f4146801440010000), (unpackWindows 9 3 5 0x1af7a5e03bc006a5e93bd2001c0020000), c679t⟩
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  decide +kernel
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583060420) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038710078) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86985677) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 16670705467
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8f032000f4f03dfc0f4f03cfc0f3f0000000030000c0f00001
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333ffc3c830ce003c830f23c3c8f0ce
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 20510705467
noncomputable def c681tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c00cc03f300003003c00000003000fc003fc00
noncomputable def c681tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc0ccf3f33c003f03c3cff300303cfc0f3fc3c
noncomputable def c681tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c681tlll c681tllr
noncomputable def c681tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d000040301000f4fcfcfc3f00cfc0f3f3fcfc
noncomputable def c681tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c800323c0c8f33d030f4fc3dff0f7f33d
noncomputable def c681tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c681tlrl c681tlrr
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c681tll c681tlr
noncomputable def c681trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf23c3cbf0f2033cbf3323f0cbfc323ccc800f2
noncomputable def c681trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3bfc0e0cc383c0e0c038f00efc038fc0e
noncomputable def c681trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c681trll c681trlr
noncomputable def c681trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03fff338003f0c0fc3cce0c338f0cefc338fcce
noncomputable def c681trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfffc3f030fc3c3f3f0fc033f
noncomputable def c681trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c681trrl c681trrr
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c681t⟩
theorem c681tlll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlll.values = true := by
  decide +kernel
theorem c681tllr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tllr.values = true := by
  decide +kernel
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c681tlll c681tllr (by decide +kernel) c681tlll_closed c681tllr_closed
theorem c681tlrl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlrl.values = true := by
  decide +kernel
theorem c681tlrr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlrr.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c681tlrl c681tlrr (by decide +kernel) c681tlrl_closed c681tlrr_closed
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trll.values = true := by
  decide +kernel
theorem c681trlr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trlr.values = true := by
  decide +kernel
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c681trll c681trlr (by decide +kernel) c681trll_closed c681trlr_closed
theorem c681trrl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trrl.values = true := by
  decide +kernel
theorem c681trrr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trrr.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c681trrl c681trrr (by decide +kernel) c681trrl_closed c681trrr_closed
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 23070705467
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7a8a2abcc000ea9aaf32b7a80027c4000e28aaf30f7a8a2abccabd2000040000680027c40000000040004480001006bd20000400f7a80027c4
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd5e00012280004d53382000800012280d7800048a035e000a296f5780028a5adeaa9aaf3000000022010008000a2940004553382
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063719971788) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf154d578006805153e3dea01454fab7a805153ebd6f154eaa807bcd53aaa01ee0146aaaf5b8051aaa01ef154eaaaf5bcd53aaa
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6ea9aa75c07b8a2a9d7bd6e28aa75c07baa6a9d7adeb354d5780002a6a99fadeb154d578003cd5355e3deb354d5780000a2a9b7
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063748187486) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 333458) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1354e2a9805154d428a80010000), (unpackWindows 10 3 5 0x2f5b80f7adea7bd6f5781af001a001c0020000), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063719971788) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063748187486) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 333458) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 21806705467
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f40001000f4f03d0c0f033fc000003000fc0003ffc
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf23fff400323c0c80ffd00ff433fd3cff43ffd
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f03ff83ffe3fff833fe0c3f8f0fe00ff8f3fe
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffcffc3fff3fffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 2622705467
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x430fc3c3f3f0fc0c0f0f03c000003000fc003f03c
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032303f7c0fd000cbf03d300f7c03d3c0f400fd
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8f3f2fcfc8f03efc3c803f2003c830f23c3c833f2
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf00f3c33cf3cf3cf0cf3c3fbf0fe0c33ff0cf
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 7742705467
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf3f03c0ccf0f33c03c0033c0000003000fc000303c
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f40c01000f4f03d3c3f3f0fc0fcf0ff3cffcf00001
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbf0f2033c833f203cc800f2000c8f032fc0c8f0f2
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c03cf0cf3cf3cffc3f8f0cffc0f830fe3c3fbf0cf
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 14142705467
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f40032000f7f0fc00004f03d0c3f0f03cfc0f3f0000000030000c0f0f0fc
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcf0fffc3fc33fffc3f830fe3c3f8f03efc0c800f2fc0f830ff
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 16702705467
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803ff000c8f032003c80001000f7f0000000030000c0f0f03d
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 20542705467
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x32000f4f03d000040ffc0fff00f0100ff0303c0c3f3f00000000300003f0033fc
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0cffc0fff0c3fc3ffe3fff803ff0cff830fe3c3f80ff2003c803f23c0f8f3fe
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 65905487
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004c3c00030003003c3c
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccf2f3c80f2c0f4032c0cb0f2
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 129905487
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbc03c3c803203c8cf200f4001c004c3c0000c00f0f303d
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 193905487
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333cbcf203c8032c0cb0f200f4001c004c3c0000c00f0f303d
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 469105487
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c0004f000000c000c00cc0
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3033bc03fc0c3320cf4f3d00c80f2
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 472305487
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef00cc3d00c80f200043010000c0030f003d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 475505487
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf000100f4cc00000c003c00c3c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f23cf40320cc80ce
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 478705487
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf000100f4cc00000c003c00c3c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00c303fc0c0f23cf40320cc80ce
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 504305487
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef00cc3d00c80f200043c10000c0030f003d
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 533105487
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0303c800e303800100f403c0000c0030f0032
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 536305487
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c80f230380010000c0030f003d
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 539505487
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e000403d0000c0030f0032
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1857905487
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70013007c0130f3c3c00030003000001
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc03303f0f200cb03203c8cf2
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 3137905487
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccf203cb0f2f3cb03dc00403df0f00003000c3c0004032
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 4417905487
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f700100f7c3c0000c0030f0001
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303ccf2c0c80f2c3cbcf2
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 8257905487
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03c8c03f00c00100f403c0000c0030f0032
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 9537905487
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f2f00c0010000c0030f003d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 15937905487
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc007c0100f7c3c0000c0030f0001
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fccf2c0c80f2c3cbcf2
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 21057905487
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203cbc0303f00010000c0030f003d
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 725105487
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dfcf00010cf0c3cf0f0f3c3300f00fc03c000000c000c03cc0
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0ccccef33bf3303c80320cc8f3df0f433dfcf40ce
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 728305487
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33f3cfcce0338ccef0cc0320cc8f3df0f433dfcf40f2
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 731505487
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f40013cf3f3c00f4c3c3303cc03c000003003c00fc03c3c
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccccefc380cef33830e303bc0e03cbf3d00c83320038f0e
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 769905487
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccf2f3c80f200cb032c3c803dc007c01f0f00003000c3c000703d
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 853105487
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf303f0033003000000c00f000f00
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7f3cf0f033c3cf0001
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3203cbc323cf7f3d00c8332
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfccefc380ce333bc33
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 856305487
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f403d30f40013cf3f3c0c04c3c3303cc03c000003003c00fc03c3c
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccccefc380cef33bcf2fcc80f2f0c8f3dfcf40320ccbc0e
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 859505487
noncomputable def c713tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c713tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfcf000100f7c3d
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c713tll c713tlr
noncomputable def c713trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e30380f2f0c8332fccbcf2
noncomputable def c713trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c713trl c713trr
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tll.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tlr.values = true := by
  decide +kernel
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713trl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trl.values = true := by
  decide +kernel
theorem c713trr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trr.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c713trl c713trr (by decide +kernel) c713trl_closed c713trr_closed
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 888305487
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20002aa50001b6dc8040006db97118cd6000aa7400880029d4000000004026b38000100011200004000000002201
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x119800058b00015db6f18002576dcde001d5db7398000005589200222aedb363358000382000800012281198055dae
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115054393) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xabb00ab5db40010000), (unpackWindows 5 3 5 0x233002319ac0020000), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115054393) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 2305905487
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007cfc000700130f3c3c00030003000cfc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc33c0c80f200f703d00cb0f2
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 3585905487
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc007cfc0007c3c0000c0030f0cfc
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cf0f2c0f403203c8cf2
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 4865905487
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df3f0001c007c3c0000c0030f0cfc
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cf0f200cb03203c8cf2
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 12545905487
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cc03203cbc330c04cfc00040c00000c0030f003d
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 16385905487
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c01f3f0001c007c3c0000c0030f0cfc
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cbcf2f0cc0f2c0f4032c0cb0f2
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 25345905487
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80010c0403d30f0cfc0000c000f00ffc
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fcbc330fcccff
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 1099505487
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3303c800e033803d33f4c3c0000c000004032
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1109105487
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c3c3cf00013c00cc00000c000c00fc0
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf30cc80f233f4ffd00c83ce
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1115505487
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f3c000403d3300fc00000c003c00c3c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cc0f23ff40320cc83ce
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1118705487
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4cfd00040c100f4fc030f0f000000c003300f3c
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff3f0cc333fccc30e0f380f200c83320038033
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1128305487
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03203c83fe000403d0000c0030f0cfd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 1131505487
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00c8c3df0f4cfd30f00010000c00f00003d
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe03c8c3ef0fbcfe
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 1144305487
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffbc3300c80f203f83c100f4c3c0000c000004cfd
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 1150705487
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c330fcc0fe00c80f20ff83c100f4c3c0000c000004cfd
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 1173105487
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d0cf0f3c0004cc03f003000000c003c00c3c
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf30f38fce0cc80f2333bc33
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 1176305487
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c0004cc00000c003c00fc0
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccce00c833203c8fce
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 1179505487
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f3c000403d3300fc00000c003c00c3c
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccce0cc80f20c38fce
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 8897905487
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d0cf0f3c0004cc03f003000000c003c00c3c
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cff3ffccccffccccf30cc80f2f0cfcf3
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 10177905487
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c0004cc00000c003c00fc0
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc3300c833203cbf33
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 21697905487
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03203cbc330ff00010000c0030f003d
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 2177905587
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f4032f007001300403df0f303c30f0c00000300000f0001
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc0ff03f0cf33cc0f3c3cccf203cb0f2f3cbcf3
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 5889905587
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c0100f703df0f00010000c0030f3001
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03c0cfc33c03303cb0f233c800f
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 16645105587
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70013007c0130f3c3c00030003000001
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0e03ff0ff33cbcf2c0c80f2c3c8c0e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 17985905587
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40323007c0100f7c3c0004c00000300030f3001
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3f03ff0fff3cbc0303cb0f233c8c3f
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 18049905587
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0f00010000c0030f3001
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f33cbcf2f00fc3f
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 18113905587
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0f00010000c0030f3001
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff00cc3fc3c8cf2f3cbc3f
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 18305905587
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f2f00cc3f000403d0000c0030f0032
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 18689905587
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc0100f703df0f00010000c0030f3001
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0ccc3fc3c8cf2f3cbc3f
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 18945905587
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2000403d00c8cfc0000c0030f3cfc
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 21806705587
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd33f0ffc0000c0030f0001
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3fe03c83f203f8c3f
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 65913447
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c0cb03d00c80c33004001c00403c0000c00c0f003d
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 7745913467
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f400100f4f3cf0f033cfcf3cc0fc00cc00c000003003c003c0003c
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccff3cbf3233c80c30cc8c32f0cbf3d0cf4f3d00c8f32
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 9025913467
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f300f000000c00f003f00
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f430100f7f3cf0f033c3cf0001
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c747tll c747tlr
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333fcf203c8cf2030cf32f0c833200c833d3cf7f3d30cbf32
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 11585913467
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f00c03303cc00c00f000000c00f003f00
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d00043010cf0f3cfcf003d
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccff03c30f030c00f303cf0f
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 65913487
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f032c0f4032300cc01000700100f0000c000c00c0f003d
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 104313547
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c01030703c0000c0000f0001
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0f80c3c30f03200f703d00c803e
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 110713547
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c100f303c00030003000001
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cc03030f0c3c0c803e00f703d00cb03e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 232313207
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c0fb03200f80c3c0f4c0100f40010000c00c004032
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 21995513207
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e30cbc32fff43fd3ff403230f43c100f7c000000c000007c3d
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c303ffcfffff83fe3ff8cfef0f80fef3f80c3
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 24555513207
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc3200c8c3200f803d30f7c000000c000007c3d
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffffe030c3fe33fbcfe3ff83c3
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 238713207
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3300c03ec0f80c300c803dc0f40010000c00c007032
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 245113227
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc070013c300013004cc003030c0cc00000c000c003c00c0c
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30c33e00fb03eccf80f20ccb33200cb03d0cf733dc0cb0f2
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 245113247
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c070c10c04001c00730130330c03300f000000c000300f0c
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3ccfb03e0cf80c3c3c833203cb33dc0f433d00c803e
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 245113267
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3c0403d0c04001c00730130330c03300f000000c000300f0c
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3ccfb03e0cf80c3c3cb33203cb032ccf40320cc803e
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 245113287
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3c0403d0c04001c00730130330c03300f000000c000300f0c
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3cc0f33ec00c0c3c0fb0f200f8332ccf403203c833e
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 251513227
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70013007c013033c0c00030003000001
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f03e030f0c333cbcf2c0c80f2c3c803e
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 251513247
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c00403dc0f7c0c0000c003030001
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ec3c8cf2f3cb03e
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 251513267
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0300010000c003033001
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ec3c8cf2f3cb03e
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 251513287
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f4032f0300010000c003033001
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f03e33cbcf200fb003
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 251513447
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0100f703df0f00010000c0030f3001
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3f3c803e03cb0f233cb03e
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 251513487
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0f00010000c0030f3001
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc300fb03ec3c8cf2f3cbc03
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 16952313207
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030cc3230f83c303f403d30f7c000000c000004032
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 20737913247
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030130c04c00100007000100c04c0c00c03000c0000003000c0303300c
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc00ff00c3303c800c33030f0032003cb003dccc04003d000cb00f2
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 20737913267
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3c0403d0c04001c00730130330c03300f000000c000300f0c
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff0c3330f03fc3cb33203cb032ccf40320cc80c3
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 20737913447
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x97792000047953d92c0042d556384f0010b7958e13c0000158cf4040000078d7501000000000008021207000002000042c0000080000045553d92c
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x10b8425de54d442e1000008092e12000026c74000400009b2d0000233d01004000035d404010042c00028570010b5de361740000000021004000009778401
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73534137556552) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x11e35d2d08b848000007020001000002c2800045633cb4210b855555563442e17955558d00465e5558cf401195de5633d0042c25de361442e15de5558d
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x42d77953e1cb8520000976f0042d55553e1c010b79554f870001155633d9c00047958cf6700000009b484c42e10026d22300011778d74bc00120000976f
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17182346106) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1208317469501) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x7958d556309779e35d0025d77957955555555633d778d000080000), (unpackWindows 5 3 6 0x42e10042cb848000100000), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73534137556552) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17182346106) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1208317469501) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 22056313207
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03070c133070010000c000004c01
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc30ccc300ff03e00cb03200f80c3
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 22059513207
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf8c32f0cbffd0ff4ffd00c8c3d0f0403d00040003003c000307c3d
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff00fc0fff3fc0c33ffbffef3fbc3e03f8cfe0ff83c3
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 23297913227
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70013007c013033c0c00030003000001
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0c3330fcc333cbcf2c0c80f2c3c80c3
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 23297913247
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c00403dc0f7c0c0000c003030001
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3c3c8cf2f3cb0c3
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 23297913267
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803dc0f4032f0300010000c003033001
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3c3c8cf2f3cb0c3
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 23297913447
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0100f703df0f00010000c0030f3001
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc3f30c03ff3c80c303cb0f233cb0c3
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 385913207
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332030c03d0cf40323c00cc00000c000c00001
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 449913227
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301c004f0c0004c013300f00c300c000003000cc00c0c
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f0f2ccc80f2030c032c0c833d00f703dccf4332
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 449913247
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3010cc04c00100c070301cc03000010000030000c0330001
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030cc0f20030f00c3c00c800f2000f7003d000cb00f2
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 449913267
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0403dc004301cc04c0c3c30f000000c003300001
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330c0f2c3c80c3c0c83320cf733d00cb332
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 449913287
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0100f4301c004c01cc04c0c3c30f000000c003300001
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f303c3cb003030c332ccc80320cf733dc0c80f2
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 488313367
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0100f4301c004c01cc04c0c3c30f000000c003300001
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f03ec3c803e030c332ccc80320cf733dc0c80f2
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 3009913387
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c80c300043010000c00303003d
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 15809913387
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0100f4301c004c01cc04c0c3c30f000000c003300001
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0c3c3c80c3330c332ccc80320cf733dc0c80f2
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 10689913427
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc80f2030cf3d00f4c3d0cf4032
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 5569913447
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4f00100c04303c000003000cc0000001
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333cf0c300c3c00f20ccf40032f00c800c3
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 15809913447
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc00c33c30fc0320ccf40032003c8003d3c00403010c0f000000c003300000007c03d
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 18369913447
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4f00100c04303c000003000cc0000001
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcf0c30ccfc00f20ccf40032f00c800c3
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 20929913447
noncomputable def c788tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x10b5d78e13c0001125cf64b000045d73d92c0042d25e384f000005e33d01000000000008015207000002000042c00000800000048d75010
noncomputable def c788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x42e109b4973511f5400002025f54800009b1d0001000026cb4000035d404010042db48d85d00000000084010000233d01004000009b48401
noncomputable def c788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1232655652204) c788tll c788tlr
noncomputable def c788trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x45e33cb4210b8575d75e35f548000007020001000002c2842e16d25d78d0046525d78cf401195d75e33d0047c26d2355442e14975d78d
noncomputable def c788trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x10b5d75cf8700011b48d75fc010b6d25cf870042d25d73e1c00044978cf6700010009b7d2800000026d21311f54009b488c00045d78cf67
noncomputable def c788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18401938242) c788trl c788trr
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1208717009725) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x5d78d25e348d74009b5d75d25d76d25c26d25e33db48d000080000), (unpackWindows 6 3 6 0x47c47d50042df548000100000), c788t⟩
theorem c788tll_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tll.values = true := by
  decide +kernel
theorem c788tlr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tlr.values = true := by
  decide +kernel
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1232655652204) c788tll c788tlr (by decide +kernel) c788tll_closed c788tlr_closed
theorem c788trl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trl.values = true := by
  decide +kernel
theorem c788trr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trr.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18401938242) c788trl c788trr (by decide +kernel) c788trl_closed c788trr_closed
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1208717009725) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 24769913447
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2bc080404dd7efee40137ffbfb9000000022010136000a77004dde0dee40000000040268380001000116000040004dc2afee4
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9befffffbd26fb7857ef49bec2bffbd26fb5fffef40020002bad0000fcc08049b98000409dcd0000ae749be8af0ab5
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57868801) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55f98130009f7e77080000057813000106e604c00241b9dc2dcd00000e08002000058a0008015f70800255f9dc2
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4dffff7f701377855fdc04dc2bf7f701375ffdfdc00257efcef26e6015e08c0025e0dcef00090abf3bc0027fefcef
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 132093971) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20815218381) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1fffebffc2bffbf357e60dc8057bc2a2bc3ff7d7ef855f78340010000), (unpackWindows 5 3 5 0x9b26e7b9a00020000), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57868801) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 132093971) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20815218381) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 1729913467
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cc000f303c3c03f000000c00f000cc0
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73013c07f010007001ccf0f3cfcf0301
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c790tll c790tlr
noncomputable def c790trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c83323cf7f3df0f433dccf4032
noncomputable def c790trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3033f0cf030f0c3c3c8cf2f3c8cc3
noncomputable def c790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c790trl c790trr
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790trl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790trl.values = true := by
  decide +kernel
theorem c790trr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790trr.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c790trl c790trr (by decide +kernel) c790trl_closed c790trr_closed
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
